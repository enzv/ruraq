// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package diag

import (
	"context"
	"io"
	"log/slog"
	"sync"
)

// Phase identifies one stage of loading or compiling a BPF program.
type Phase string

const (
	Load     Phase = "load"
	MIR      Phase = "mir"
	Analyze  Phase = "analyze"
	Lower    Phase = "lower"
	Regalloc Phase = "regalloc"
	Emit     Phase = "emit"
	Verify   Phase = "verify"
)

// NewLogger constructs an isolated compiler logger. A nil writer disables all
// output. Phase filters suppress informational and debug records outside the
// selected phases while leaving warnings and errors visible.
func NewLogger(w io.Writer, level slog.Level, jsonFormat bool, phases ...Phase) *slog.Logger {
	if w == nil {
		return slog.New(slog.DiscardHandler)
	}
	writer := &synchronizedWriter{writer: w}
	opts := &slog.HandlerOptions{
		Level: level,
		ReplaceAttr: func(groups []string, attr slog.Attr) slog.Attr {
			if !jsonFormat && len(groups) == 0 && attr.Key == slog.TimeKey {
				return slog.Attr{}
			}
			return attr
		},
	}
	var handler slog.Handler
	if jsonFormat {
		handler = slog.NewJSONHandler(writer, opts)
	} else {
		text := slog.NewTextHandler(writer, opts)
		handler = &compilerTextHandler{writer: writer, text: text}
	}
	if len(phases) != 0 {
		allowed := make(map[Phase]struct{}, len(phases))
		for _, phase := range phases {
			allowed[phase] = struct{}{}
		}
		handler = &phaseFilterHandler{next: handler, allowed: allowed}
	}
	return slog.New(handler)
}

type synchronizedWriter struct {
	mu     sync.Mutex
	writer io.Writer
}

func (w *synchronizedWriter) Write(p []byte) (int, error) {
	w.mu.Lock()
	defer w.mu.Unlock()
	return w.writer.Write(p)
}

type compilerTextHandler struct {
	writer io.Writer
	text   slog.Handler
}

func (h *compilerTextHandler) Enabled(ctx context.Context, level slog.Level) bool {
	return h.text.Enabled(ctx, level)
}

func (h *compilerTextHandler) Handle(ctx context.Context, record slog.Record) error {
	if record.Level >= slog.LevelWarn {
		_, err := io.WriteString(h.writer, record.Message+"\n")
		return err
	}
	return h.text.Handle(ctx, record)
}

func (h *compilerTextHandler) WithAttrs(attrs []slog.Attr) slog.Handler {
	return &compilerTextHandler{writer: h.writer, text: h.text.WithAttrs(attrs)}
}

func (h *compilerTextHandler) WithGroup(name string) slog.Handler {
	return &compilerTextHandler{writer: h.writer, text: h.text.WithGroup(name)}
}

type phaseFilterHandler struct {
	next     slog.Handler
	allowed  map[Phase]struct{}
	phase    Phase
	hasPhase bool
}

func (h *phaseFilterHandler) Enabled(ctx context.Context, level slog.Level) bool {
	if !h.next.Enabled(ctx, level) {
		return false
	}
	if level >= slog.LevelWarn {
		return true
	}
	if !h.hasPhase {
		return false
	}
	_, ok := h.allowed[h.phase]
	return ok
}

func (h *phaseFilterHandler) Handle(ctx context.Context, record slog.Record) error {
	if !h.Enabled(ctx, record.Level) {
		return nil
	}
	return h.next.Handle(ctx, record)
}

func (h *phaseFilterHandler) WithAttrs(attrs []slog.Attr) slog.Handler {
	filtered := *h
	for _, attr := range attrs {
		if attr.Key == "phase" && attr.Value.Kind() == slog.KindString {
			filtered.phase = Phase(attr.Value.String())
			filtered.hasPhase = true
		}
	}
	filtered.next = h.next.WithAttrs(attrs)
	return &filtered
}

func (h *phaseFilterHandler) WithGroup(name string) slog.Handler {
	filtered := *h
	filtered.next = h.next.WithGroup(name)
	return &filtered
}
