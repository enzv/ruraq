# Contributing

Contributions to Ruraq are submitted under the Developer Certificate of Origin
(DCO). Add a sign-off to every commit with `git commit -s`. The sign-off states
that you have the right to submit the contribution under the terms of the
project's licenses.

For example:

```text
Signed-off-by: Your Name <you@example.com>
```

Use the SPDX license identifier and copyright header required for the file's
area. Userspace Go code uses `Apache-2.0`. Go programs under `internal/testdata/`
use `(GPL-2.0-only OR BSD-2-Clause)`. Keep the generator in `cmd/ruraq/mkalldocs.go`
in sync with any headers in generated Go files.
