---
title: "Standard Library Coverage"
description: "Empirical compilation and Linux verifier coverage for Go standard library packages."
layout: "stdlib"
weight: 20
---

Derived directly from raw TestStdlibAudit go test -json logs. Observed results record representative package probes compiled from reachable Go SSA or kernel contracts and are not independent proofs of full package support. Operations requiring GC, dynamic goroutines, or userspace syscalls remain unsupported.
