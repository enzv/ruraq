module ruraq.dev

go 1.27.0

tool ruraq.dev/cmd/ruraq

require (
	// Preserves arena address-space casts when loading ELF objects.
	github.com/cilium/ebpf v0.22.1-0.20261223201447-2192186692d5
	golang.org/x/sys v0.50.0
	golang.org/x/tools v0.53.0
)

require (
	golang.org/x/mod v0.43.0 // indirect
	golang.org/x/sync v0.25.0 // indirect
)
