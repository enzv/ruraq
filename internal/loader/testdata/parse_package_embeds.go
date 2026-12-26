// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package p

import "embed"

//go:embed hello.txt
var greeting string

//go:embed hello.txt
var raw []byte

//go:embed assets
var tree embed.FS
