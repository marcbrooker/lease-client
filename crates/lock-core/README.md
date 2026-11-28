# distributed-lock-core

The sans-IO decision core of
[distributed-lock-client](https://crates.io/crates/distributed-lock-client).

**This crate is an implementation detail.** It is published only because
`distributed-lock-client` depends on it. It has no stability promise of its
own and is released in lockstep with that crate, which pins it to an exact
version. Use `distributed-lock-client` instead.

One function, `step(cfg, me, state, event, now, nonce) -> (state, command)`,
makes every decision the lock client makes: when to read, wait, write,
renew and release, and how to resolve a conflicting or ambiguous write. It
does no I/O, reads no clock, has no dependencies, is `no_std` and contains
no `unsafe` code.

Charon and Aeneas translate this crate into Lean. The repository proves
there that it never panics, dates leases conservatively, and refines a Veil
model of the lock protocol. See the
[repository README](https://github.com/marcbrooker/lease-client#readme) for
what is proved, model-checked and tested.

Licensed under the Apache License, Version 2.0.
