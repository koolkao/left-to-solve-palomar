/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
Ported from github.com/koolkao/gillibert-fair-traversal-abelian (v1.18.0, commit
83cd7f03e4e65f6dc8d8a5129acd3402f8efe239) to Lean v4.36.0 and the module system.
-/
module

public import FairTraversal.FTGPFam

/-! Spoke steps between syntactically different but equal coordinates (used by the generated family modules). -/

@[expose] public section


namespace FTGPF
open FTGP FTGPN FTGPC

lemma zOIe {m : ℕ} {k : ℤ} {q : ZMod m} {a b : ℤ} (h : a = b) :
    stepB m k (embZ q (a, false)) (embZ q (b, true)) = true := by subst h; exact zOI a
lemma zIOe {m : ℕ} {k : ℤ} {q : ZMod m} {a b : ℤ} (h : a = b) :
    stepB m k (embZ q (a, true)) (embZ q (b, false)) = true := by subst h; exact zIO a

end FTGPF
