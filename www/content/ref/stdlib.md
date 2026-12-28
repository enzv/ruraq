---
title: "Standard Library Coverage"
description: "Compilation, verifier acceptance and execution parity for Go standard library symbols."
layout: "stdlib"
weight: 20
---

The audit uses representative tests and generated probes for in-scope symbols. A verified result means the compiled program matched Go on the tested inputs. An accepted probe only establishes that the kernel verifier accepted the program. The combined view requires the same result on every listed kernel.
