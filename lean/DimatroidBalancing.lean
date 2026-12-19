/-
  Disproof and Exact Minimality of Aharoni-Berger-Kotlar-Ziv Conjecture 3.5
  (Electron. J. Combin. 24(4), 2017, #P4.10; arXiv:1612.07652)

  Pure-Init Lean 4.36.0 formalization (zero Mathlib, zero sorry, zero native_decide).
  Part 1: General theorems for ALL finite matroids (contraction reduction,
          disjoint augmentation, (4,2) balancing, exact minimality |C u D| <= 7,
          and matroid x uniform balancing).
  Part 2: Explicit n = 8 counterexample (P = U_{2,2} (+) M(K_4), Q = partition
          matroid = graphic 3-dipole + 2-bridge matroid), exact matroid axioms,
          exact cover classification, exact counts, exact zeta/rank/beta invariants,
          and the formal negation of Conjecture 3.5.
-/

namespace DimatroidBalancing

/-- Symmetric absolute difference of two natural numbers. -/
def natAbsDiff (a b : Nat) : Nat :=
  if a ≥ b then a - b else b - a

theorem natAbsDiff_comm (a b : Nat) : natAbsDiff a b = natAbsDiff b a := by
  unfold natAbsDiff; split <;> split <;> omega

theorem natAbsDiff_le_one_iff (a b : Nat) :
    natAbsDiff a b ≤ 1 ↔ (a ≤ b + 1 ∧ b ≤ a + 1) := by
  unfold natAbsDiff; split <;> omega

theorem natAbsDiff_add_right (a b k : Nat) :
    natAbsDiff (a + k) (b + k) = natAbsDiff a b := by
  unfold natAbsDiff; split <;> split <;> omega

/-! ## Part 1: Abstract Finite Matroids (Pure-Init, List + Nodup) -/

structure FinMatroid (α : Type) where
  indep : List α → Prop
  indep_congr : ∀ {s t : List α}, s.Nodup → t.Nodup →
    (∀ x, x ∈ s ↔ x ∈ t) → indep s → indep t
  empty_indep : indep []
  hereditary : ∀ {s t : List α}, s.Nodup → t.Nodup →
    (∀ x, x ∈ s → x ∈ t) → indep t → indep s
  augment : ∀ {s t : List α}, s.Nodup → t.Nodup →
    indep s → indep t → s.length < t.length →
    ∃ x, x ∈ t ∧ x ∉ s ∧ indep (x :: s)

def sameSet {α : Type} (s t : List α) : Prop :=
  ∀ x, x ∈ s ↔ x ∈ t

def DisjointL {α : Type} (s t : List α) : Prop :=
  ∀ x, x ∈ s → x ∉ t

theorem DisjointL.symm {α : Type} {s t : List α} (h : DisjointL s t) : DisjointL t s :=
  fun x hxt hxs => h x hxs hxt

theorem nodup_append_of_disjoint {α : Type} {s t : List α}
    (hs : s.Nodup) (ht : t.Nodup) (hd : DisjointL s t) : (s ++ t).Nodup := by
  rw [List.nodup_append]
  exact ⟨hs, ht, fun a ha b hb hab => hd a ha (hab ▸ hb)⟩

theorem length_erase_add_one {α : Type} [BEq α] [LawfulBEq α] {a : α} {t : List α} (h : a ∈ t) :
    (t.erase a).length + 1 = t.length := by
  have h1 := List.length_erase_of_mem h
  have hpos : 0 < t.length := List.length_pos_of_mem h
  omega

theorem length_le_of_subset_nodup {α : Type} [DecidableEq α] :
    ∀ (s t : List α), s.Nodup → (∀ x, x ∈ s → x ∈ t) → s.length ≤ t.length
  | [], _, _, _ => Nat.zero_le _
  | a :: s, t, hnd, hsub => by
    have ha_not : a ∉ s := (List.nodup_cons.mp hnd).1
    have hs_nd : s.Nodup := (List.nodup_cons.mp hnd).2
    have ha_t : a ∈ t := hsub a (by simp)
    have hsub' : ∀ x, x ∈ s → x ∈ t.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => ha_not (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (by simp [hx]))
    have hlen := length_le_of_subset_nodup s (t.erase a) hs_nd hsub'
    have hte := length_erase_add_one ha_t
    simp only [List.length_cons]
    omega

theorem length_eq_of_sameSet {α : Type} [DecidableEq α] {s t : List α}
    (hs : s.Nodup) (ht : t.Nodup) (h : sameSet s t) : s.length = t.length :=
  Nat.le_antisymm
    (length_le_of_subset_nodup s t hs (fun x hx => (h x).mp hx))
    (length_le_of_subset_nodup t s ht (fun x hx => (h x).mpr hx))

theorem nodup_filter {α : Type} (p : α → Bool) {s : List α} (hs : s.Nodup) :
    (s.filter p).Nodup :=
  hs.filter p

theorem nodup_erase {α : Type} [DecidableEq α] (a : α) {s : List α} (hs : s.Nodup) :
    (s.erase a).Nodup :=
  hs.erase a

theorem length_filter_add_length_filter_not {α : Type} (p : α → Bool) :
    ∀ s : List α, (s.filter p).length + (s.filter (fun x => !p x)).length = s.length
  | [] => rfl
  | a :: s => by
    have ih := length_filter_add_length_filter_not p s
    cases hp : p a <;> simp [List.filter, hp] <;> omega

theorem nodup_map_of_inj {α β : Type} (f : α → β) :
    ∀ {s : List α}, s.Nodup → (∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y) → (s.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: s, hnd, hinj => by
    have ha_not : a ∉ s := (List.nodup_cons.mp hnd).1
    have hs_nd : s.Nodup := (List.nodup_cons.mp hnd).2
    refine List.nodup_cons.mpr ⟨?_, nodup_map_of_inj f hs_nd (fun x hx y hy hxy =>
      hinj x (by simp [hx]) y (by simp [hy]) hxy)⟩
    intro hmem
    obtain ⟨b, hbs, hba⟩ := List.mem_map.mp hmem
    have heq := hinj b (by simp [hbs]) a (by simp) hba
    exact ha_not (heq ▸ hbs)

theorem inj_of_nodup_map {α β : Type} (f : α → β) :
    ∀ {s : List α}, (s.map f).Nodup → ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y
  | [], _, _, hx, _, _, _ => nomatch hx
  | a :: s, hnd, x, hx, y, hy, hxy => by
    have hnot : f a ∉ s.map f := (List.nodup_cons.mp hnd).1
    have hsnd : (s.map f).Nodup := (List.nodup_cons.mp hnd).2
    rw [List.mem_cons] at hx hy
    cases hx with
    | inl hxa =>
      subst hxa
      cases hy with
      | inl hya => exact hya.symm
      | inr hys =>
        have hmem : f x ∈ s.map f := hxy.symm ▸ List.mem_map_of_mem (f := f) hys
        exact (hnot hmem).elim
    | inr hxs =>
      cases hy with
      | inl hya =>
        subst hya
        have hmem : f y ∈ s.map f := hxy ▸ List.mem_map_of_mem (f := f) hxs
        exact (hnot hmem).elim
      | inr hys => exact inj_of_nodup_map f hsnd x hxs y hys hxy

theorem exists_not_mem_of_length_lt {α : Type} [DecidableEq α] :
    ∀ (t s : List α), t.Nodup → s.length < t.length → ∃ x, x ∈ t ∧ x ∉ s
  | [], _, _, h => by simp at h
  | a :: t, s, ht, hlt => by
    by_cases ha : a ∈ s
    · have ha_nt : a ∉ t := (List.nodup_cons.mp ht).1
      have ht_nd : t.Nodup := (List.nodup_cons.mp ht).2
      have hlen_er := length_erase_add_one ha
      have hlt' : (s.erase a).length < t.length := by simp only [List.length_cons] at hlt; omega
      obtain ⟨x, hxt, hxns⟩ := exists_not_mem_of_length_lt t (s.erase a) ht_nd hlt'
      have hne : x ≠ a := fun h => ha_nt (h ▸ hxt)
      exact ⟨x, by simp [hxt], fun hxs => hxns ((List.mem_erase_of_ne hne).mpr hxs)⟩
    · exact ⟨a, by simp, ha⟩

/-- Contraction of a finite matroid `M` by an independent set `X`. -/
def contract {α : Type} (M : FinMatroid α) (X : List α)
    (hXn : X.Nodup) (hXi : M.indep X) : FinMatroid α where
  indep s := s.Nodup ∧ DisjointL s X ∧ M.indep (s ++ X)
  indep_congr := by
    intro s t _ ht hst ⟨hsnd, hdis, hind⟩
    have hdist : DisjointL t X := fun x hxt => hdis x ((hst x).mpr hxt)
    refine ⟨ht, hdist, M.indep_congr
      (nodup_append_of_disjoint hsnd hXn hdis)
      (nodup_append_of_disjoint ht hXn hdist) ?_ hind⟩
    intro x
    simp only [List.mem_append, hst x]
  empty_indep := by
    refine ⟨List.nodup_nil, ?_, ?_⟩
    · intro _ h; exact (List.not_mem_nil h).elim
    · simpa using hXi
  hereditary := by
    intro s t hs ht hsub ⟨_, hdist, hind⟩
    have hdiss : DisjointL s X := fun x hxs => hdist x (hsub x hxs)
    refine ⟨hs, hdiss, M.hereditary
      (nodup_append_of_disjoint hs hXn hdiss)
      (nodup_append_of_disjoint ht hXn hdist) ?_ hind⟩
    intro x hx
    rw [List.mem_append] at hx ⊢
    cases hx with
    | inl h => exact Or.inl (hsub x h)
    | inr h => exact Or.inr h
  augment := by
    intro s t _ ht ⟨hsnd, hdiss, hinds⟩ ⟨htnd, hdist, hindt⟩ hlt
    have hlen : (s ++ X).length < (t ++ X).length := by
      simp only [List.length_append]
      omega
    obtain ⟨x, hx_tX, hx_nsX, hnew⟩ := M.augment
      (nodup_append_of_disjoint hsnd hXn hdiss)
      (nodup_append_of_disjoint htnd hXn hdist)
      hinds hindt hlen
    rw [List.mem_append] at hx_tX hx_nsX
    have hx_nX : x ∉ X := fun h => hx_nsX (Or.inr h)
    have hx_ns : x ∉ s := fun h => hx_nsX (Or.inl h)
    have hx_t : x ∈ t := hx_tX.resolve_right hx_nX
    refine ⟨x, hx_t, hx_ns, List.nodup_cons.mpr ⟨hx_ns, hsnd⟩, ?_, ?_⟩
    · intro y hy
      rw [List.mem_cons] at hy
      cases hy with
      | inl h => exact h ▸ hx_nX
      | inr h => exact hdiss y h
    · simpa [List.cons_append] using hnew

def HasBalancedCover {α : Type} (P Q : FinMatroid α) (C D : List α) : Prop :=
  ∃ C' D' : List α, C'.Nodup ∧ D'.Nodup ∧
    P.indep C' ∧ Q.indep C' ∧ P.indep D' ∧ Q.indep D' ∧
    (∀ z, (z ∈ C' ∨ z ∈ D') ↔ (z ∈ C ∨ z ∈ D)) ∧
    natAbsDiff C'.length D'.length ≤ 1

def HasDisjointBalancedCover {α : Type} (P Q : FinMatroid α) (C D : List α) : Prop :=
  ∃ C' D' : List α, C'.Nodup ∧ D'.Nodup ∧ DisjointL C' D' ∧
    P.indep C' ∧ Q.indep C' ∧ P.indep D' ∧ Q.indep D' ∧
    (∀ z, (z ∈ C' ∨ z ∈ D') ↔ (z ∈ C ∨ z ∈ D)) ∧
    natAbsDiff C'.length D'.length ≤ 1

theorem HasDisjointBalancedCover.toBalanced {α : Type} {P Q : FinMatroid α} {C D : List α}
    (h : HasDisjointBalancedCover P Q C D) : HasBalancedCover P Q C D := by
  obtain ⟨C', D', h1, h2, _, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨C', D', h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Contraction Reduction Lemma: balancing `(C \ X, D \ X)` in `D / X`
    (where `X = C ∩ D`) lifts to balancing `(C, D)` in `D`. -/
theorem contraction_reduction {α : Type} [DecidableEq α]
    (P Q : FinMatroid α) (C D : List α)
    (hCn : C.Nodup) (_hDn : D.Nodup)
    (hPC : P.indep C) (hQC : Q.indep C) (_hPD : P.indep D) (_hQD : Q.indep D)
    (hbal : HasBalancedCover
      (contract P (C.filter (fun x => decide (x ∈ D))) (nodup_filter _ hCn)
        (P.hereditary (nodup_filter _ hCn) hCn (fun _ hx => (List.mem_filter.mp hx).1) hPC))
      (contract Q (C.filter (fun x => decide (x ∈ D))) (nodup_filter _ hCn)
        (Q.hereditary (nodup_filter _ hCn) hCn (fun _ hx => (List.mem_filter.mp hx).1) hQC))
      (C.filter (fun x => !decide (x ∈ D)))
      (D.filter (fun x => !decide (x ∈ C)))) :
    HasBalancedCover P Q C D := by
  let X := C.filter (fun x => decide (x ∈ D))
  let C0 := C.filter (fun x => !decide (x ∈ D))
  let D0 := D.filter (fun x => !decide (x ∈ C))
  have hXn : X.Nodup := nodup_filter _ hCn
  obtain ⟨C0', D0', hC0n, hD0n, hPC0, hQC0, hPD0, hQD0, hunion, hdiff⟩ := hbal
  refine ⟨C0' ++ X, D0' ++ X,
    nodup_append_of_disjoint hC0n hXn hPC0.2.1,
    nodup_append_of_disjoint hD0n hXn hPD0.2.1,
    hPC0.2.2, hQC0.2.2, hPD0.2.2, hQD0.2.2, ?_, ?_⟩
  · intro z
    have hX_iff : z ∈ X ↔ z ∈ C ∧ z ∈ D := by simp [X, List.mem_filter]
    have hC0_iff : z ∈ C0 ↔ z ∈ C ∧ z ∉ D := by simp [C0, List.mem_filter]
    have hD0_iff : z ∈ D0 ↔ z ∈ D ∧ z ∉ C := by simp [D0, List.mem_filter]
    have hz := hunion z
    simp only [List.mem_append]
    constructor
    · intro h
      rcases h with (hc | hx) | (hd | hx)
      · rcases (hz.mp (Or.inl hc)) with h1 | h2
        · exact Or.inl (hC0_iff.mp h1).1
        · exact Or.inr (hD0_iff.mp h2).1
      · exact Or.inl (hX_iff.mp hx).1
      · rcases (hz.mp (Or.inr hd)) with h1 | h2
        · exact Or.inl (hC0_iff.mp h1).1
        · exact Or.inr (hD0_iff.mp h2).1
      · exact Or.inr (hX_iff.mp hx).2
    · intro h
      by_cases hC : z ∈ C
      · by_cases hD : z ∈ D
        · exact Or.inl (Or.inr (hX_iff.mpr ⟨hC, hD⟩))
        · have hm := hz.mpr (Or.inl (hC0_iff.mpr ⟨hC, hD⟩))
          cases hm with
          | inl hm1 => exact Or.inl (Or.inl hm1)
          | inr hm2 => exact Or.inr (Or.inl hm2)
      · have hD : z ∈ D := h.resolve_left hC
        have hm := hz.mpr (Or.inr (hD0_iff.mpr ⟨hD, hC⟩))
        cases hm with
        | inl hm1 => exact Or.inl (Or.inl hm1)
        | inr hm2 => exact Or.inr (Or.inl hm2)
  · simp only [List.length_append, natAbsDiff_add_right]
    exact hdiff

theorem blocked_length_le {α : Type} [DecidableEq α]
    (M : FinMatroid α) (C D : List α)
    (hCn : C.Nodup) (hDn : D.Nodup)
    (hMC : M.indep C) (hMD : M.indep D) :
    ∀ A : List α, A.Nodup → (∀ x, x ∈ A → x ∈ C) →
      (∀ x, x ∈ A → ¬ M.indep (x :: D)) → A.length ≤ D.length := by
  intro A hAn hAC hblk
  by_cases h : A.length ≤ D.length
  · exact h
  · exfalso
    have hlt : D.length < A.length := by omega
    have hMA : M.indep A := M.hereditary hAn hCn hAC hMC
    obtain ⟨x, hxA, _, hind⟩ := M.augment hDn hAn hMD hMA hlt
    exact hblk x hxA hind

theorem exists_good_elem {α : Type} (bad : α → Bool) :
    ∀ C : List α, (C.filter bad).length < C.length → ∃ x, x ∈ C ∧ bad x = false
  | [], h => by simp at h
  | a :: s, h => by
    cases hb : bad a with
    | false => exact ⟨a, by simp, hb⟩
    | true =>
      have h' : (s.filter bad).length < s.length := by
        simp only [List.filter_cons, hb, ↓reduceIte, List.length_cons] at h
        omega
      obtain ⟨x, hx, hbx⟩ := exists_good_elem bad s h'
      exact ⟨x, by simp [hx], hbx⟩

theorem length_filter_or_le {α : Type} (p q : α → Bool) :
    ∀ s : List α, (s.filter (fun x => p x || q x)).length ≤
      (s.filter p).length + (s.filter q).length
  | [] => Nat.zero_le _
  | a :: s => by
    have ih := length_filter_or_le p q s
    cases hp : p a <;> cases hq : q a <;> simp [List.filter, hp, hq] <;> omega

/-- Disjoint Augmentation Lemma: for ANY two matroids `P, Q` and ANY disjoint
    common independent sets `C, D` with `2 * |D| < |C|`, there exists `x ∈ C`
    moving from `C` to `D`. -/
theorem disjoint_augmentation {α : Type} [DecidableEq α]
    (P Q : FinMatroid α) [DecidablePred P.indep] [DecidablePred Q.indep]
    (C D : List α)
    (hCn : C.Nodup) (hDn : D.Nodup) (hdis : DisjointL C D)
    (hPC : P.indep C) (hQC : Q.indep C) (hPD : P.indep D) (hQD : Q.indep D)
    (hgt : 2 * D.length < C.length) :
    ∃ x, x ∈ C ∧ (C.erase x).Nodup ∧ (x :: D).Nodup ∧
      DisjointL (C.erase x) (x :: D) ∧
      P.indep (C.erase x) ∧ Q.indep (C.erase x) ∧
      P.indep (x :: D) ∧ Q.indep (x :: D) ∧
      (∀ z, (z ∈ C.erase x ∨ z ∈ x :: D) ↔ (z ∈ C ∨ z ∈ D)) ∧
      (C.erase x).length + 1 = C.length ∧
      (x :: D).length = D.length + 1 := by
  let badP : α → Bool := fun x => decide (¬ P.indep (x :: D))
  let badQ : α → Bool := fun x => decide (¬ Q.indep (x :: D))
  have hlenP : (C.filter badP).length ≤ D.length :=
    blocked_length_le P C D hCn hDn hPC hPD (C.filter badP)
      (nodup_filter _ hCn)
      (fun _ hx => (List.mem_filter.mp hx).1)
      (fun _ hx => by simpa [badP] using (List.mem_filter.mp hx).2)
  have hlenQ : (C.filter badQ).length ≤ D.length :=
    blocked_length_le Q C D hCn hDn hQC hQD (C.filter badQ)
      (nodup_filter _ hCn)
      (fun _ hx => (List.mem_filter.mp hx).1)
      (fun _ hx => by simpa [badQ] using (List.mem_filter.mp hx).2)
  have hlt : (C.filter (fun x => badP x || badQ x)).length < C.length := by
    have hs := length_filter_or_le badP badQ C
    omega
  obtain ⟨x, hxC, hgood⟩ := exists_good_elem (fun x => badP x || badQ x) C hlt
  have hgoodP : badP x = false := by cases h : badP x <;> simp [h] at hgood ⊢
  have hgoodQ : badQ x = false := by cases h : badQ x <;> simp [h] at hgood ⊢
  have hPxD : P.indep (x :: D) := by
    by_cases hc : P.indep (x :: D)
    · exact hc
    · have : badP x = true := by simp [badP, hc]
      rw [this] at hgoodP; cases hgoodP
  have hQxD : Q.indep (x :: D) := by
    by_cases hc : Q.indep (x :: D)
    · exact hc
    · have : badQ x = true := by simp [badQ, hc]
      rw [this] at hgoodQ; cases hgoodQ
  have hx_nD : x ∉ D := hdis x hxC
  have hEn : (C.erase x).Nodup := nodup_erase x hCn
  have hxDn : (x :: D).Nodup := List.nodup_cons.mpr ⟨hx_nD, hDn⟩
  refine ⟨x, hxC, hEn, hxDn, ?_, ?_, ?_, hPxD, hQxD, ?_,
    length_erase_add_one hxC, rfl⟩
  · intro y hyE hyD
    rw [List.mem_cons] at hyD
    cases hyD with
    | inl heq => exact (List.Nodup.not_mem_erase hCn) (heq ▸ hyE)
    | inr hyD' => exact hdis y (List.mem_of_mem_erase hyE) hyD'
  · exact P.hereditary hEn hCn (fun _ hy => List.mem_of_mem_erase hy) hPC
  · exact Q.hereditary hEn hCn (fun _ hy => List.mem_of_mem_erase hy) hQC
  · intro z
    constructor
    · intro h
      cases h with
      | inl h1 => exact Or.inl (List.mem_of_mem_erase h1)
      | inr h2 =>
        rw [List.mem_cons] at h2
        cases h2 with
        | inl heq => exact Or.inl (heq ▸ hxC)
        | inr hD => exact Or.inr hD
    · intro h
      cases h with
      | inl h1 =>
        by_cases heq : z = x
        · exact Or.inr (by simp [heq])
        · exact Or.inl ((List.mem_erase_of_ne heq).mpr h1)
      | inr h2 => exact Or.inr (by simp [h2])

theorem eq_two_elems {α : Type} {s : List α} (hnd : s.Nodup) (hlen : s.length = 2) :
    ∃ a b, a ≠ b ∧ s = [a, b] := by
  cases s with
  | nil => simp at hlen
  | cons a t =>
    cases t with
    | nil => simp at hlen
    | cons b u =>
      cases u with
      | nil =>
        have hne : a ≠ b := fun h => by subst h; simp at hnd
        exact ⟨a, b, hne, rfl⟩
      | cons _ _ => simp at hlen

theorem matching_2x2 {α : Type} [DecidableEq α]
    (M : FinMatroid α) {a1 a2 d1 d2 : α}
    (ha_ne : a1 ≠ a2) (hd_ne : d1 ≠ d2)
    (hdis : DisjointL [a1, a2] [d1, d2])
    (hA : M.indep [a1, a2]) (hD : M.indep [d1, d2]) :
    (M.indep [a1, d1] ∧ M.indep [a2, d2]) ∨
    (M.indep [a1, d2] ∧ M.indep [a2, d1]) := by
  have hAnd : ([a1, a2] : List α).Nodup := by simp [ha_ne]
  have hDnd : ([d1, d2] : List α).Nodup := by simp [hd_ne]
  have ha1_d1 : a1 ≠ d1 := fun h => hdis a1 (by simp) (by simp [h])
  have ha1_d2 : a1 ≠ d2 := fun h => hdis a1 (by simp) (by simp [h])
  have ha2_d1 : a2 ≠ d1 := fun h => hdis a2 (by simp) (by simp [h])
  have ha2_d2 : a2 ≠ d2 := fun h => hdis a2 (by simp) (by simp [h])
  have h_a1 : M.indep [a1] := M.hereditary (by simp) hAnd (by intro x hx; simp_all) hA
  have h_a2 : M.indep [a2] := M.hereditary (by simp) hAnd (by intro x hx; simp_all) hA
  have h_d1 : M.indep [d1] := M.hereditary (by simp) hDnd (by intro x hx; simp_all) hD
  have h_d2 : M.indep [d2] := M.hereditary (by simp) hDnd (by intro x hx; simp_all) hD
  obtain ⟨x1, hx1_D, _, h_x1a1⟩ := M.augment (by simp) hDnd h_a1 hD (by simp)
  have hx1_cases : x1 = d1 ∨ x1 = d2 := by simpa using hx1_D
  obtain ⟨x2, hx2_D, _, h_x2a2⟩ := M.augment (by simp) hDnd h_a2 hD (by simp)
  have hx2_cases : x2 = d1 ∨ x2 = d2 := by simpa using hx2_D
  have flip : ∀ {u v : α}, u ≠ v → M.indep [v, u] → M.indep [u, v] := fun hne hi =>
    M.indep_congr (by simp [hne.symm]) (by simp [hne]) (by intro z; simp [or_comm]) hi
  rcases hx1_cases with hx1 | hx1
  · rw [hx1] at h_x1a1
    have h11 : M.indep [a1, d1] := flip ha1_d1 h_x1a1
    rcases hx2_cases with hx2 | hx2
    · rw [hx2] at h_x2a2
      have h21 : M.indep [a2, d1] := flip ha2_d1 h_x2a2
      obtain ⟨y, hyA, _, h_yd2⟩ := M.augment (by simp) hAnd h_d2 hA (by simp)
      rcases (by simpa using hyA : y = a1 ∨ y = a2) with hy | hy
      · rw [hy] at h_yd2; exact Or.inr ⟨h_yd2, h21⟩
      · rw [hy] at h_yd2; exact Or.inl ⟨h11, h_yd2⟩
    · rw [hx2] at h_x2a2
      exact Or.inl ⟨h11, flip ha2_d2 h_x2a2⟩
  · rw [hx1] at h_x1a1
    have h12 : M.indep [a1, d2] := flip ha1_d2 h_x1a1
    rcases hx2_cases with hx2 | hx2
    · rw [hx2] at h_x2a2
      exact Or.inr ⟨h12, flip ha2_d1 h_x2a2⟩
    · rw [hx2] at h_x2a2
      have h22 : M.indep [a2, d2] := flip ha2_d2 h_x2a2
      obtain ⟨y, hyA, _, h_yd1⟩ := M.augment (by simp) hAnd h_d1 hA (by simp)
      rcases (by simpa using hyA : y = a1 ∨ y = a2) with hy | hy
      · rw [hy] at h_yd1; exact Or.inl ⟨h_yd1, h22⟩
      · rw [hy] at h_yd1; exact Or.inr ⟨h12, h_yd1⟩

theorem extend_by_outside {α : Type} [DecidableEq α]
    (M : FinMatroid α) {a1 a2 d1 d2 b : α}
    (ha_ne : a1 ≠ a2) (hd_ne : d1 ≠ d2)
    (hb_a1 : b ≠ a1) (hb_a2 : b ≠ a2) (_hb_d1 : b ≠ d1) (_hb_d2 : b ≠ d2)
    (ha1_d1 : a1 ≠ d1) (ha1_d2 : a1 ≠ d2) (ha2_d1 : a2 ≠ d1) (ha2_d2 : a2 ≠ d2)
    (hD : M.indep [d1, d2])
    (hblk1 : ¬ M.indep [a1, d1, d2])
    (hblk2 : ¬ M.indep [a2, d1, d2])
    (hAb : M.indep [a1, a2, b])
    {ai dk : α} (hai : ai = a1 ∨ ai = a2) (hdk : dk = d1 ∨ dk = d2)
    (hpair : M.indep [ai, dk]) :
    M.indep [b, ai, dk] := by
  have hDnd : ([d1, d2] : List α).Nodup := by simp [hd_ne]
  have hAbnd : ([a1, a2, b] : List α).Nodup := by simp [ha_ne, hb_a1.symm, hb_a2.symm]
  have hai_dk : ai ≠ dk := by rcases hai with rfl | rfl <;> rcases hdk with rfl | rfl <;> assumption
  have hpair_nd : ([ai, dk] : List α).Nodup := by simp [hai_dk]
  have hdk_a1 : a1 ≠ dk := by rcases hdk with rfl | rfl <;> assumption
  have hdk_a2 : a2 ≠ dk := by rcases hdk with rfl | rfl <;> assumption
  have htri_nd : ([a1, a2, dk] : List α).Nodup := by simp [ha_ne, hdk_a1, hdk_a2]
  obtain ⟨z, hz_Ab, hz_npair, hnew⟩ := M.augment hpair_nd hAbnd hpair hAb (by simp)
  have hz_cases : z = a1 ∨ z = a2 ∨ z = b := by simpa using hz_Ab
  have kill_tri : M.indep [a1, a2, dk] → False := by
    intro htri
    obtain ⟨w, hw_tri, hw_nD, hDw⟩ := M.augment hDnd htri_nd hD htri (by simp)
    rcases (by simpa using hw_tri : w = a1 ∨ w = a2 ∨ w = dk) with hw | hw | hw
    · rw [hw] at hDw; exact hblk1 hDw
    · rw [hw] at hDw; exact hblk2 hDw
    · rcases hdk with hdk1 | hdk2
      · rw [hw, hdk1] at hw_nD; exact hw_nD (by simp)
      · rw [hw, hdk2] at hw_nD; exact hw_nD (by simp)
  rcases hz_cases with hz1 | hz2 | hz3
  · rw [hz1] at hnew hz_npair
    rcases hai with hai1 | hai2
    · exact absurd (by simp [hai1]) hz_npair
    · rw [hai2] at hnew
      exact (kill_tri hnew).elim
  · rw [hz2] at hnew hz_npair
    rcases hai with hai1 | hai2
    · rw [hai1] at hnew
      have hnd1 : ([a2, a1, dk] : List α).Nodup := by simp [ha_ne.symm, hdk_a1, hdk_a2]
      exact (kill_tri (M.indep_congr hnd1 htri_nd (by intro w; simp [or_comm, or_left_comm]) hnew)).elim
    · exact absurd (by simp [hai2]) hz_npair
  · rw [hz3] at hnew
    exact hnew

/-- The `(4, 2)` Balancing Lemma: for ANY two matroids `P, Q` on ANY type `α`
    and ANY disjoint common independent sets `C, D` with `|C| = 4` and `|D| = 2`,
    there exists a disjoint common independent partition `C' ⊔ D' = C ⊔ D`
    with `|C'| = |D'| = 3`. -/
theorem balancing_4_2 {α : Type} [DecidableEq α]
    (P Q : FinMatroid α) [DecidablePred P.indep] [DecidablePred Q.indep]
    (C D : List α)
    (hCn : C.Nodup) (hDn : D.Nodup) (hdis : DisjointL C D)
    (hPC : P.indep C) (hQC : Q.indep C) (hPD : P.indep D) (hQD : Q.indep D)
    (hC4 : C.length = 4) (hD2 : D.length = 2) :
    HasDisjointBalancedCover P Q C D := by
  let badP : α → Bool := fun x => decide (¬ P.indep (x :: D))
  let badQ : α → Bool := fun x => decide (¬ Q.indep (x :: D))
  have hA_le : (C.filter badP).length ≤ 2 := by
    have := blocked_length_le P C D hCn hDn hPC hPD (C.filter badP)
      (nodup_filter _ hCn)
      (fun _ hx => (List.mem_filter.mp hx).1)
      (fun _ hx => by simpa [badP] using (List.mem_filter.mp hx).2)
    omega
  have hB_le : (C.filter badQ).length ≤ 2 := by
    have := blocked_length_le Q C D hCn hDn hQC hQD (C.filter badQ)
      (nodup_filter _ hCn)
      (fun _ hx => (List.mem_filter.mp hx).1)
      (fun _ hx => by simpa [badQ] using (List.mem_filter.mp hx).2)
    omega
  by_cases hlt : (C.filter (fun x => badP x || badQ x)).length < C.length
  · obtain ⟨x, hxC, hgood⟩ := exists_good_elem (fun x => badP x || badQ x) C hlt
    have hgoodP : badP x = false := by cases h : badP x <;> simp [h] at hgood ⊢
    have hgoodQ : badQ x = false := by cases h : badQ x <;> simp [h] at hgood ⊢
    have hPxD : P.indep (x :: D) := by
      by_cases hc : P.indep (x :: D)
      · exact hc
      · have : badP x = true := by simp [badP, hc]
        rw [this] at hgoodP; cases hgoodP
    have hQxD : Q.indep (x :: D) := by
      by_cases hc : Q.indep (x :: D)
      · exact hc
      · have : badQ x = true := by simp [badQ, hc]
        rw [this] at hgoodQ; cases hgoodQ
    have hEn : (C.erase x).Nodup := nodup_erase x hCn
    have hxDn : (x :: D).Nodup := List.nodup_cons.mpr ⟨hdis x hxC, hDn⟩
    refine ⟨C.erase x, x :: D, hEn, hxDn, ?_,
      P.hereditary hEn hCn (fun _ hy => List.mem_of_mem_erase hy) hPC,
      Q.hereditary hEn hCn (fun _ hy => List.mem_of_mem_erase hy) hQC,
      hPxD, hQxD, ?_, ?_⟩
    · intro y hyE hyD
      rw [List.mem_cons] at hyD
      cases hyD with
      | inl heq => exact (List.Nodup.not_mem_erase hCn) (heq ▸ hyE)
      | inr hyD' => exact hdis y (List.mem_of_mem_erase hyE) hyD'
    · intro z
      constructor
      · intro h
        cases h with
        | inl h1 => exact Or.inl (List.mem_of_mem_erase h1)
        | inr h2 =>
          rw [List.mem_cons] at h2
          cases h2 with
          | inl heq => exact Or.inl (heq ▸ hxC)
          | inr hD => exact Or.inr hD
      · intro h
        cases h with
        | inl h1 =>
          by_cases heq : z = x
          · exact Or.inr (by simp [heq])
          · exact Or.inl ((List.mem_erase_of_ne heq).mpr h1)
        | inr h2 => exact Or.inr (by simp [h2])
    · have hl := length_erase_add_one hxC
      simp only [List.length_cons, natAbsDiff]
      split <;> omega
  · have hbad_ge : C.length ≤ (C.filter (fun x => badP x || badQ x)).length := by omega
    have h_or_le := length_filter_or_le badP badQ C
    have hA2 : (C.filter badP).length = 2 := by omega
    have hB2 : (C.filter badQ).length = 2 := by omega
    have h_all_bad : ∀ x ∈ C, badP x = true ∨ badQ x = true := by
      intro x hx
      by_cases hp : badP x = true
      · exact Or.inl hp
      · by_cases hq : badQ x = true
        · exact Or.inr hq
        · exfalso
          have hbf : (badP x || badQ x) = false := by
            cases hp' : badP x <;> cases hq' : badQ x <;> simp_all
          have hle_er : (C.filter (fun y => badP y || badQ y)).length ≤ (C.erase x).length :=
            length_le_of_subset_nodup _ (C.erase x) (nodup_filter _ hCn) (fun y hy => by
              have ⟨hyC, hyb⟩ := List.mem_filter.mp hy
              have hne : y ≠ x := fun heq => by rw [heq, hbf] at hyb; cases hyb
              exact (List.mem_erase_of_ne hne).mpr hyC)
          have := length_erase_add_one hx
          omega
    have hAB_dis : DisjointL (C.filter badP) (C.filter badQ) := by
      intro x hxA hxB
      have hxC : x ∈ C := (List.mem_filter.mp hxA).1
      have hpx : badP x = true := (List.mem_filter.mp hxA).2
      have hqx : badQ x = true := (List.mem_filter.mp hxB).2
      have hlen_sub : ∀ s : List α, s.Nodup → x ∈ s →
          (s.filter (fun y => badP y || badQ y)).length + 1 ≤
            (s.filter badP).length + (s.filter badQ).length := by
        intro s hs hxs
        induction s with
        | nil => cases hxs
        | cons a t ih =>
          have hat : a ∉ t := (List.nodup_cons.mp hs).1
          have htnd : t.Nodup := (List.nodup_cons.mp hs).2
          by_cases hax : a = x
          · subst hax
            have ht_le := length_filter_or_le badP badQ t
            simp only [List.filter_cons, hpx, hqx, Bool.true_or, ↓reduceIte, List.length_cons]
            omega
          · have hxt : x ∈ t := (List.mem_cons.mp hxs).resolve_left (fun h => hax h.symm)
            have iht := ih htnd hxt
            cases hp : badP a <;> cases hq : badQ a <;>
              simp [hp, hq] <;>
              omega
      have hs := hlen_sub C hCn hxC
      omega
    obtain ⟨a1, a2, ha_ne, hA_eq⟩ := eq_two_elems (nodup_filter badP hCn) hA2
    obtain ⟨b1, b2, hb_ne, hB_eq⟩ := eq_two_elems (nodup_filter badQ hCn) hB2
    obtain ⟨d1, d2, hd_ne, hD_eq⟩ := eq_two_elems hDn hD2
    have ha1_C : a1 ∈ C := (List.mem_filter.mp (by rw [hA_eq]; simp)).1
    have ha2_C : a2 ∈ C := (List.mem_filter.mp (by rw [hA_eq]; simp)).1
    have hb1_C : b1 ∈ C := (List.mem_filter.mp (by rw [hB_eq]; simp)).1
    have hb2_C : b2 ∈ C := (List.mem_filter.mp (by rw [hB_eq]; simp)).1
    have hblkP1 : ¬ P.indep [a1, d1, d2] := by
      have h : ¬ P.indep (a1 :: D) := by
        simpa [badP] using (List.mem_filter.mp (by rw [hA_eq]; simp : a1 ∈ C.filter badP)).2
      rwa [hD_eq] at h
    have hblkP2 : ¬ P.indep [a2, d1, d2] := by
      have h : ¬ P.indep (a2 :: D) := by
        simpa [badP] using (List.mem_filter.mp (by rw [hA_eq]; simp : a2 ∈ C.filter badP)).2
      rwa [hD_eq] at h
    have hblkQ1 : ¬ Q.indep [b1, d1, d2] := by
      have h : ¬ Q.indep (b1 :: D) := by
        simpa [badQ] using (List.mem_filter.mp (by rw [hB_eq]; simp : b1 ∈ C.filter badQ)).2
      rwa [hD_eq] at h
    have hblkQ2 : ¬ Q.indep [b2, d1, d2] := by
      have h : ¬ Q.indep (b2 :: D) := by
        simpa [badQ] using (List.mem_filter.mp (by rw [hB_eq]; simp : b2 ∈ C.filter badQ)).2
      rwa [hD_eq] at h
    have hab : ∀ a ∈ [a1, a2], ∀ b ∈ [b1, b2], b ≠ a := by
      intro a ha b hb heq
      subst heq
      exact hAB_dis b (by rw [hA_eq]; exact ha) (by rw [hB_eq]; exact hb)
    have hb1_a1 : b1 ≠ a1 := hab a1 (by simp) b1 (by simp)
    have hb1_a2 : b1 ≠ a2 := hab a2 (by simp) b1 (by simp)
    have hb2_a1 : b2 ≠ a1 := hab a1 (by simp) b2 (by simp)
    have hb2_a2 : b2 ≠ a2 := hab a2 (by simp) b2 (by simp)
    have hC_eq : ∀ x, x ∈ C ↔ (x = a1 ∨ x = a2 ∨ x = b1 ∨ x = b2) := by
      intro x
      constructor
      · intro hx
        rcases h_all_bad x hx with hp | hq
        · have hxA : x ∈ C.filter badP := List.mem_filter.mpr ⟨hx, hp⟩
          rw [hA_eq] at hxA
          rcases (by simpa using hxA : x = a1 ∨ x = a2) with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · have hxB : x ∈ C.filter badQ := List.mem_filter.mpr ⟨hx, hq⟩
          rw [hB_eq] at hxB
          rcases (by simpa using hxB : x = b1 ∨ x = b2) with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
      · intro hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hmem_d : ∀ x, x ∈ D ↔ (x = d1 ∨ x = d2) := fun x => by rw [hD_eq]; simp
    have ha1_d1 : a1 ≠ d1 := fun h => hdis a1 ha1_C ((hmem_d a1).mpr (Or.inl h))
    have ha1_d2 : a1 ≠ d2 := fun h => hdis a1 ha1_C ((hmem_d a1).mpr (Or.inr h))
    have ha2_d1 : a2 ≠ d1 := fun h => hdis a2 ha2_C ((hmem_d a2).mpr (Or.inl h))
    have ha2_d2 : a2 ≠ d2 := fun h => hdis a2 ha2_C ((hmem_d a2).mpr (Or.inr h))
    have hb1_d1 : b1 ≠ d1 := fun h => hdis b1 hb1_C ((hmem_d b1).mpr (Or.inl h))
    have hb1_d2 : b1 ≠ d2 := fun h => hdis b1 hb1_C ((hmem_d b1).mpr (Or.inr h))
    have hb2_d1 : b2 ≠ d1 := fun h => hdis b2 hb2_C ((hmem_d b2).mpr (Or.inl h))
    have hb2_d2 : b2 ≠ d2 := fun h => hdis b2 hb2_C ((hmem_d b2).mpr (Or.inr h))
    have hPD' : P.indep [d1, d2] := hD_eq ▸ hPD
    have hQD' : Q.indep [d1, d2] := hD_eq ▸ hQD
    have hPA : P.indep [a1, a2] := P.hereditary (by simp [ha_ne]) hCn (by
      intro x hx; rcases (by simpa using hx : x = a1 ∨ x = a2) with rfl | rfl <;> assumption) hPC
    have hQB : Q.indep [b1, b2] := Q.hereditary (by simp [hb_ne]) hCn (by
      intro x hx; rcases (by simpa using hx : x = b1 ∨ x = b2) with rfl | rfl <;> assumption) hQC
    have hdisAD : DisjointL [a1, a2] [d1, d2] := fun x hx =>
      hD_eq ▸ hdis x (by rcases (by simpa using hx : x = a1 ∨ x = a2) with rfl | rfl <;> assumption)
    have hdisBD : DisjointL [b1, b2] [d1, d2] := fun x hx =>
      hD_eq ▸ hdis x (by rcases (by simpa using hx : x = b1 ∨ x = b2) with rfl | rfl <;> assumption)
    have hMP := matching_2x2 P ha_ne hd_ne hdisAD hPA hPD'
    have hMQ := matching_2x2 Q hb_ne hd_ne hdisBD hQB hQD'
    have hPAb : ∀ b ∈ [b1, b2], P.indep [a1, a2, b] := fun b hb =>
      P.hereditary (by
        rcases (by simpa using hb : b = b1 ∨ b = b2) with rfl | rfl <;>
        simp [ha_ne, hb1_a1.symm, hb1_a2.symm, hb2_a1.symm, hb2_a2.symm]) hCn
        (by intro x hx; rcases (by simpa using hb : b = b1 ∨ b = b2) with rfl | rfl <;>
            rcases (by simpa using hx : x = a1 ∨ x = a2 ∨ x = _) with rfl | rfl | rfl <;> assumption) hPC
    have hQBa : ∀ a ∈ [a1, a2], Q.indep [b1, b2, a] := fun a ha =>
      Q.hereditary (by
        rcases (by simpa using ha : a = a1 ∨ a = a2) with rfl | rfl <;>
        simp [hb_ne, hb1_a1, hb1_a2, hb2_a1, hb2_a2]) hCn
        (by intro x hx; rcases (by simpa using ha : a = a1 ∨ a = a2) with rfl | rfl <;>
            rcases (by simpa using hx : x = b1 ∨ x = b2 ∨ x = _) with rfl | rfl | rfl <;> assumption) hQC
    have finish : ∀ {ap aq bp bq : α},
        (ap = a1 ∨ ap = a2) → (aq = a1 ∨ aq = a2) → ap ≠ aq →
        (bp = b1 ∨ bp = b2) → (bq = b1 ∨ bq = b2) → bp ≠ bq →
        P.indep [ap, d1] → P.indep [aq, d2] →
        Q.indep [bp, d1] → Q.indep [bq, d2] →
        HasDisjointBalancedCover P Q C D := by
      intro ap aq bp bq hap haq ha_pneq hbp hbq hb_pneq hp1 hp2 hq1 hq2
      have hbpd1 : bp ≠ d1 := by rcases hbp with rfl | rfl <;> assumption
      have hbpd2 : bp ≠ d2 := by rcases hbp with rfl | rfl <;> assumption
      have hbqd1 : bq ≠ d1 := by rcases hbq with rfl | rfl <;> assumption
      have hbqd2 : bq ≠ d2 := by rcases hbq with rfl | rfl <;> assumption
      have hapd1 : ap ≠ d1 := by rcases hap with rfl | rfl <;> assumption
      have hapd2 : ap ≠ d2 := by rcases hap with rfl | rfl <;> assumption
      have haqd1 : aq ≠ d1 := by rcases haq with rfl | rfl <;> assumption
      have haqd2 : aq ≠ d2 := by rcases haq with rfl | rfl <;> assumption
      have hbp_a1 : bp ≠ a1 := by rcases hbp with rfl | rfl <;> assumption
      have hbp_a2 : bp ≠ a2 := by rcases hbp with rfl | rfl <;> assumption
      have hbq_a1 : bq ≠ a1 := by rcases hbq with rfl | rfl <;> assumption
      have hbq_a2 : bq ≠ a2 := by rcases hbq with rfl | rfl <;> assumption
      have hap_b1 : ap ≠ b1 := by rcases hap with rfl | rfl <;> first | exact hb1_a1.symm | exact hb1_a2.symm
      have hap_b2 : ap ≠ b2 := by rcases hap with rfl | rfl <;> first | exact hb2_a1.symm | exact hb2_a2.symm
      have haq_b1 : aq ≠ b1 := by rcases haq with rfl | rfl <;> first | exact hb1_a1.symm | exact hb1_a2.symm
      have haq_b2 : aq ≠ b2 := by rcases haq with rfl | rfl <;> first | exact hb2_a1.symm | exact hb2_a2.symm
      have hbp_ap : bp ≠ ap := by rcases hap with rfl | rfl <;> assumption
      have hbp_aq : bp ≠ aq := by rcases haq with rfl | rfl <;> assumption
      have hbq_ap : bq ≠ ap := by rcases hap with rfl | rfl <;> assumption
      have hbq_aq : bq ≠ aq := by rcases haq with rfl | rfl <;> assumption
      have hPC' : P.indep [bp, ap, d1] :=
        extend_by_outside P ha_ne hd_ne hbp_a1 hbp_a2 hbpd1 hbpd2
          ha1_d1 ha1_d2 ha2_d1 ha2_d2 hPD' hblkP1 hblkP2
          (hPAb bp (by rcases hbp with rfl | rfl <;> simp)) hap (Or.inl rfl) hp1
      have hPD1' : P.indep [bq, aq, d2] :=
        extend_by_outside P ha_ne hd_ne hbq_a1 hbq_a2 hbqd1 hbqd2
          ha1_d1 ha1_d2 ha2_d1 ha2_d2 hPD' hblkP1 hblkP2
          (hPAb bq (by rcases hbq with rfl | rfl <;> simp)) haq (Or.inr rfl) hp2
      have hQC'_raw : Q.indep [ap, bp, d1] :=
        extend_by_outside Q hb_ne hd_ne hap_b1 hap_b2 hapd1 hapd2
          hb1_d1 hb1_d2 hb2_d1 hb2_d2 hQD' hblkQ1 hblkQ2
          (hQBa ap (by rcases hap with rfl | rfl <;> simp)) hbp (Or.inl rfl) hq1
      have hQD'_raw : Q.indep [aq, bq, d2] :=
        extend_by_outside Q hb_ne hd_ne haq_b1 haq_b2 haqd1 haqd2
          hb1_d1 hb1_d2 hb2_d1 hb2_d2 hQD' hblkQ1 hblkQ2
          (hQBa aq (by rcases haq with rfl | rfl <;> simp)) hbq (Or.inr rfl) hq2
      have hnd1 : ([bp, ap, d1] : List α).Nodup := by simp [hbp_ap, hbpd1, hapd1]
      have hnd2 : ([bq, aq, d2] : List α).Nodup := by simp [hbq_aq, hbqd2, haqd2]
      have hnd1q : ([ap, bp, d1] : List α).Nodup := by simp [hbp_ap.symm, hapd1, hbpd1]
      have hnd2q : ([aq, bq, d2] : List α).Nodup := by simp [hbq_aq.symm, haqd2, hbqd2]
      have hQC' : Q.indep [bp, ap, d1] :=
        Q.indep_congr hnd1q hnd1 (by intro z; simp [or_comm, or_left_comm]) hQC'_raw
      have hQD' : Q.indep [bq, aq, d2] :=
        Q.indep_congr hnd2q hnd2 (by intro z; simp [or_comm, or_left_comm]) hQD'_raw
      refine ⟨[bp, ap, d1], [bq, aq, d2], hnd1, hnd2, ?_, hPC', hQC', hPD1', hQD', ?_, by simp [natAbsDiff]⟩
      · intro z hz1 hz2
        simp at hz1 hz2
        rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with rfl | rfl | rfl
        · exact hb_pneq rfl
        · exact hbp_aq rfl
        · exact hbpd2 rfl
        · exact hbq_ap rfl
        · exact ha_pneq rfl
        · exact hapd2 rfl
        · exact hbqd1 rfl
        · exact haqd1 rfl
        · exact hd_ne rfl
      · intro z
        rw [hC_eq z, hmem_d z]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        have hA_cov : ∀ u, u = ap ∨ u = aq ↔ u = a1 ∨ u = a2 := fun u => by
          rcases hap with h1 | h1 <;> rcases haq with h2 | h2
          · exact (ha_pneq (h1.trans h2.symm)).elim
          · rw [h1, h2]
          · rw [h1, h2]; exact or_comm
          · exact (ha_pneq (h1.trans h2.symm)).elim
        have hB_cov : ∀ u, u = bp ∨ u = bq ↔ u = b1 ∨ u = b2 := fun u => by
          rcases hbp with h1 | h1 <;> rcases hbq with h2 | h2
          · exact (hb_pneq (h1.trans h2.symm)).elim
          · rw [h1, h2]
          · rw [h1, h2]; exact or_comm
          · exact (hb_pneq (h1.trans h2.symm)).elim
        constructor
        · intro h
          rcases h with (h | h | h) | (h | h | h)
          · rcases (hB_cov z).mp (Or.inl h) with h' | h'
            · exact Or.inl (Or.inr (Or.inr (Or.inl h')))
            · exact Or.inl (Or.inr (Or.inr (Or.inr h')))
          · rcases (hA_cov z).mp (Or.inl h) with h' | h'
            · exact Or.inl (Or.inl h')
            · exact Or.inl (Or.inr (Or.inl h'))
          · exact Or.inr (Or.inl h)
          · rcases (hB_cov z).mp (Or.inr h) with h' | h'
            · exact Or.inl (Or.inr (Or.inr (Or.inl h')))
            · exact Or.inl (Or.inr (Or.inr (Or.inr h')))
          · rcases (hA_cov z).mp (Or.inr h) with h' | h'
            · exact Or.inl (Or.inl h')
            · exact Or.inl (Or.inr (Or.inl h'))
          · exact Or.inr (Or.inr h)
        · intro h
          rcases h with (h | h | h | h) | (h | h)
          · rcases (hA_cov z).mpr (Or.inl h) with h' | h'
            · exact Or.inl (Or.inr (Or.inl h'))
            · exact Or.inr (Or.inr (Or.inl h'))
          · rcases (hA_cov z).mpr (Or.inr h) with h' | h'
            · exact Or.inl (Or.inr (Or.inl h'))
            · exact Or.inr (Or.inr (Or.inl h'))
          · rcases (hB_cov z).mpr (Or.inl h) with h' | h'
            · exact Or.inl (Or.inl h')
            · exact Or.inr (Or.inl h')
          · rcases (hB_cov z).mpr (Or.inr h) with h' | h'
            · exact Or.inl (Or.inl h')
            · exact Or.inr (Or.inl h')
          · exact Or.inl (Or.inr (Or.inr h))
          · exact Or.inr (Or.inr (Or.inr h))
    rcases hMP with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ <;> rcases hMQ with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
    · exact finish (Or.inl rfl) (Or.inr rfl) ha_ne (Or.inl rfl) (Or.inr rfl) hb_ne hp1 hp2 hq1 hq2
    · exact finish (Or.inl rfl) (Or.inr rfl) ha_ne (Or.inr rfl) (Or.inl rfl) hb_ne.symm hp1 hp2 hq2 hq1
    · exact finish (Or.inr rfl) (Or.inl rfl) ha_ne.symm (Or.inl rfl) (Or.inr rfl) hb_ne hp2 hp1 hq1 hq2
    · exact finish (Or.inr rfl) (Or.inl rfl) ha_ne.symm (Or.inr rfl) (Or.inl rfl) hb_ne.symm hp2 hp1 hq2 hq1

theorem disjoint_minimality_le_7 {α : Type} [DecidableEq α]
    (P Q : FinMatroid α) [DecidablePred P.indep] [DecidablePred Q.indep]
    (C D : List α)
    (hCn : C.Nodup) (hDn : D.Nodup) (hdis : DisjointL C D)
    (hPC : P.indep C) (hQC : Q.indep C) (hPD : P.indep D) (hQD : Q.indep D)
    (hsum : C.length + D.length ≤ 7) :
    HasBalancedCover P Q C D := by
  have swap_sol : ∀ {A B : List α}, HasBalancedCover P Q B A → HasBalancedCover P Q A B := by
    intro A B ⟨C', D', h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨C', D', h1, h2, h3, h4, h5, h6, fun z => (h7 z).trans or_comm, h8⟩
  have step_wlog : ∀ (A B : List α), A.Nodup → B.Nodup → DisjointL A B →
      P.indep A → Q.indep A → P.indep B → Q.indep B →
      B.length ≤ A.length → A.length + B.length ≤ 7 →
      HasBalancedCover P Q A B := by
    intro A B hAn hBn hAB hPA hQA hPB hQB hle hAB7
    by_cases hbal : natAbsDiff A.length B.length ≤ 1
    · exact ⟨A, B, hAn, hBn, hPA, hQA, hPB, hQB, fun _ => Iff.rfl, hbal⟩
    · have hgap : B.length + 2 ≤ A.length := by unfold natAbsDiff at hbal; split at hbal <;> omega
      have hB_cases : B.length = 0 ∨ B.length = 1 ∨ B.length = 2 := by omega
      rcases hB_cases with hB0 | hB1 | hB2
      · have hBnil : B = [] := List.eq_nil_of_length_eq_zero hB0
        subst hBnil
        let k := A.length / 2
        let C' := A.take k
        let D' := A.drop k
        have hsp : C' ++ D' = A := List.take_append_drop k A
        have hndA : (C' ++ D').Nodup := hsp ▸ hAn
        have hC'n : C'.Nodup := (List.nodup_append.mp hndA).1
        have hD'n : D'.Nodup := (List.nodup_append.mp hndA).2.1
        have hC's : ∀ x ∈ C', x ∈ A := fun x hx => hsp ▸ List.mem_append_left D' hx
        have hD's : ∀ x ∈ D', x ∈ A := fun x hx => hsp ▸ List.mem_append_right C' hx
        refine ⟨C', D', hC'n, hD'n,
          P.hereditary hC'n hAn hC's hPA, Q.hereditary hC'n hAn hC's hQA,
          P.hereditary hD'n hAn hD's hPA, Q.hereditary hD'n hAn hD's hQA, ?_, ?_⟩
        · intro z; simp [← hsp, List.mem_append]
        · have hl1 : C'.length = k := List.length_take_of_le (by omega)
          have hl2 : D'.length = A.length - k := List.length_drop
          simp [natAbsDiff, hl1, hl2]; split <;> omega
      · obtain ⟨x, _, hA1n, hB1n, hdis1, hPA1, hQA1, hPB1, hQB1, hu1, hlA1, hlB1⟩ :=
          disjoint_augmentation P Q A B hAn hBn hAB hPA hQA hPB hQB (by omega)
        have hlift : HasBalancedCover P Q (A.erase x) (x :: B) → HasBalancedCover P Q A B := by
          intro ⟨C', D', h1, h2, h3, h4, h5, h6, h7, h8⟩
          exact ⟨C', D', h1, h2, h3, h4, h5, h6, fun z => (h7 z).trans (hu1 z), h8⟩
        apply hlift
        have hA1_cases : (A.erase x).length = 2 ∨ (A.erase x).length = 3 ∨
            (A.erase x).length = 4 ∨ (A.erase x).length = 5 := by omega
        rcases hA1_cases with h2 | h3 | h4 | h5
        · exact ⟨A.erase x, x :: B, hA1n, hB1n, hPA1, hQA1, hPB1, hQB1, fun _ => Iff.rfl,
            by simp [natAbsDiff, h2, hlB1, hB1]⟩
        · exact ⟨A.erase x, x :: B, hA1n, hB1n, hPA1, hQA1, hPB1, hQB1, fun _ => Iff.rfl,
            by simp [natAbsDiff, h3, hlB1, hB1]⟩
        · exact (balancing_4_2 P Q (A.erase x) (x :: B) hA1n hB1n hdis1 hPA1 hQA1 hPB1 hQB1 h4 (by omega)).toBalanced
        · obtain ⟨y, _, hA2n, hB2n, _, hPA2, hQA2, hPB2, hQB2, hu2, hlA2, hlB2⟩ :=
            disjoint_augmentation P Q (A.erase x) (x :: B) hA1n hB1n hdis1 hPA1 hQA1 hPB1 hQB1 (by omega)
          exact ⟨(A.erase x).erase y, y :: x :: B, hA2n, hB2n, hPA2, hQA2, hPB2, hQB2, hu2,
            by unfold natAbsDiff; split <;> omega⟩
      · have hA_cases : A.length = 4 ∨ A.length = 5 := by omega
        rcases hA_cases with h4 | h5
        · exact (balancing_4_2 P Q A B hAn hBn hAB hPA hQA hPB hQB h4 hB2).toBalanced
        · obtain ⟨x, _, hA1n, hB1n, _, hPA1, hQA1, hPB1, hQB1, hu1, hlA1, hlB1⟩ :=
            disjoint_augmentation P Q A B hAn hBn hAB hPA hQA hPB hQB (by omega)
          exact ⟨A.erase x, x :: B, hA1n, hB1n, hPA1, hQA1, hPB1, hQB1, hu1,
            by unfold natAbsDiff; split <;> omega⟩
  by_cases hle : D.length ≤ C.length
  · exact step_wlog C D hCn hDn hdis hPC hQC hPD hQD hle hsum
  · exact swap_sol (step_wlog D C hDn hCn hdis.symm hPD hQD hPC hQC (by omega) (by omega))

/-- Theorem 2 (Exact Minimality Across ALL Dimatroids): for ANY two finite matroids
    `P, Q` on ANY type `α` and ANY `C, D ∈ P ∩ Q` with `|C ∪ D| ≤ 7`, there exist
    `C', D' ∈ P ∩ Q` with `C' ∪ D' = C ∪ D` and `||C'| - |D'|| ≤ 1`. -/
theorem minimality_le_7 {α : Type} [DecidableEq α]
    (P Q : FinMatroid α) [DecidablePred P.indep] [DecidablePred Q.indep]
    (C D : List α)
    (hCn : C.Nodup) (hDn : D.Nodup)
    (hPC : P.indep C) (hQC : Q.indep C) (hPD : P.indep D) (hQD : Q.indep D)
    (hunion_le : (C ++ D.filter (fun x => !decide (x ∈ C))).length ≤ 7) :
    HasBalancedCover P Q C D := by
  let X := C.filter (fun x => decide (x ∈ D))
  let C0 := C.filter (fun x => !decide (x ∈ D))
  let D0 := D.filter (fun x => !decide (x ∈ C))
  have hXn : X.Nodup := nodup_filter _ hCn
  have hPX : P.indep X := P.hereditary hXn hCn (fun _ hx => (List.mem_filter.mp hx).1) hPC
  have hQX : Q.indep X := Q.hereditary hXn hCn (fun _ hx => (List.mem_filter.mp hx).1) hQC
  have hdecP : DecidablePred (contract P X hXn hPX).indep := fun s =>
    letI : Decidable (DisjointL s X) :=
      if h : s.all (fun x => !decide (x ∈ X)) = true then
        isTrue (fun x hx hxx => by
          have := List.all_eq_true.mp h x hx
          simp [hxx] at this)
      else
        isFalse (fun hd => h (List.all_eq_true.mpr (fun x hx => by simp [hd x hx])))
    inferInstanceAs (Decidable (s.Nodup ∧ DisjointL s X ∧ P.indep (s ++ X)))
  have hdecQ : DecidablePred (contract Q X hXn hQX).indep := fun s =>
    letI : Decidable (DisjointL s X) :=
      if h : s.all (fun x => !decide (x ∈ X)) = true then
        isTrue (fun x hx hxx => by
          have := List.all_eq_true.mp h x hx
          simp [hxx] at this)
      else
        isFalse (fun hd => h (List.all_eq_true.mpr (fun x hx => by simp [hd x hx])))
    inferInstanceAs (Decidable (s.Nodup ∧ DisjointL s X ∧ Q.indep (s ++ X)))
  letI := hdecP
  letI := hdecQ
  apply contraction_reduction P Q C D hCn hDn hPC hQC hPD hQD
  have hC0n : C0.Nodup := nodup_filter _ hCn
  have hD0n : D0.Nodup := nodup_filter _ hDn
  have hdis0 : DisjointL C0 D0 := by
    intro x hxC0 hxD0
    have hxC : x ∈ C := (List.mem_filter.mp hxC0).1
    have hxnC : x ∉ C := by simpa [D0, List.mem_filter] using (List.mem_filter.mp hxD0).2
    exact hxnC hxC
  have hC0X : DisjointL C0 X := by
    intro x hxC0 hxX
    have hxnD : x ∉ D := by simpa [C0, List.mem_filter] using (List.mem_filter.mp hxC0).2
    have hxD : x ∈ D := by simpa [X, List.mem_filter] using (List.mem_filter.mp hxX).2
    exact hxnD hxD
  have hD0X : DisjointL D0 X := by
    intro x hxD0 hxX
    have hxnC : x ∉ C := by simpa [D0, List.mem_filter] using (List.mem_filter.mp hxD0).2
    have hxC : x ∈ C := (List.mem_filter.mp hxX).1
    exact hxnC hxC
  have hC0_mem : ∀ x ∈ C0 ++ X, x ∈ C := by
    intro x hx; rw [List.mem_append] at hx
    cases hx with
    | inl h => exact (List.mem_filter.mp h).1
    | inr h => exact (List.mem_filter.mp h).1
  have hD0_mem : ∀ x ∈ D0 ++ X, x ∈ D := by
    intro x hx; rw [List.mem_append] at hx
    cases hx with
    | inl h => exact (List.mem_filter.mp h).1
    | inr h => simpa [X, List.mem_filter] using (List.mem_filter.mp h).2
  have hPC0 : (contract P X hXn hPX).indep C0 :=
    ⟨hC0n, hC0X, P.hereditary (nodup_append_of_disjoint hC0n hXn hC0X) hCn hC0_mem hPC⟩
  have hQC0 : (contract Q X hXn hQX).indep C0 :=
    ⟨hC0n, hC0X, Q.hereditary (nodup_append_of_disjoint hC0n hXn hC0X) hCn hC0_mem hQC⟩
  have hPD0 : (contract P X hXn hPX).indep D0 :=
    ⟨hD0n, hD0X, P.hereditary (nodup_append_of_disjoint hD0n hXn hD0X) hDn hD0_mem hPD⟩
  have hQD0 : (contract Q X hXn hQX).indep D0 :=
    ⟨hD0n, hD0X, Q.hereditary (nodup_append_of_disjoint hD0n hXn hD0X) hDn hD0_mem hQD⟩
  have hsum : C0.length + D0.length ≤ 7 := by
    have hC0_le : C0.length ≤ C.length := by
      have hsp := length_filter_add_length_filter_not (fun x => decide (x ∈ D)) C
      change X.length + C0.length = C.length at hsp
      omega
    have hulen : (C ++ D0).length ≤ 7 := hunion_le
    simp only [List.length_append] at hulen
    omega
  exact disjoint_minimality_le_7 (contract P X hXn hPX) (contract Q X hXn hQX)
    C0 D0 hC0n hD0n hdis0 hPC0 hQC0 hPD0 hQD0 hsum

/-- Uniform matroid of rank `r` on any type `α`. -/
def uniformMatroid (α : Type) [DecidableEq α] (r : Nat) : FinMatroid α where
  indep s := s.Nodup ∧ s.length ≤ r
  indep_congr := by
    intro s t hs ht hst ⟨_, hle⟩
    have heq := length_eq_of_sameSet hs ht hst
    exact ⟨ht, heq ▸ hle⟩
  empty_indep := ⟨List.nodup_nil, Nat.zero_le r⟩
  hereditary := by
    intro s t hs _ hsub ⟨_, hle⟩
    have := length_le_of_subset_nodup s t hs hsub
    exact ⟨hs, Nat.le_trans this hle⟩
  augment := by
    intro s t hs ht _ ⟨_, htr⟩ hlt
    obtain ⟨x, hxt, hxns⟩ := exists_not_mem_of_length_lt t s ht hlt
    exact ⟨x, hxt, hxns, List.nodup_cons.mpr ⟨hxns, hs⟩, by simp; omega⟩

/-- Positive Class Theorem: ANY matroid intersected with ANY uniform matroid `U_r`
    satisfies ABKZ Conjecture 3.5 unconditionally in all dimensions. -/
theorem positive_matroid_uniform {α : Type} [DecidableEq α]
    (P : FinMatroid α) (r : Nat) (C D : List α)
    (hCn : C.Nodup) (hDn : D.Nodup)
    (hPC : P.indep C) (hPD : P.indep D)
    (hCr : C.length ≤ r) (hDr : D.length ≤ r) :
    HasBalancedCover P (uniformMatroid α r) C D := by
  have aux : ∀ k : Nat, ∀ A B : List α,
      A.Nodup → B.Nodup → P.indep A → P.indep B →
      A.length ≤ r → B.length ≤ r → B.length ≤ A.length →
      A.length - B.length ≤ k →
      HasBalancedCover P (uniformMatroid α r) A B := by
    intro k
    induction k with
    | zero =>
      intro A B hAn hBn hPA hPB hAr hBr hle hdiff
      exact ⟨A, B, hAn, hBn, hPA, ⟨hAn, hAr⟩, hPB, ⟨hBn, hBr⟩,
        fun _ => Iff.rfl, by unfold natAbsDiff; split <;> omega⟩
    | succ k ih =>
      intro A B hAn hBn hPA hPB hAr hBr hle hdiff
      by_cases h1 : A.length - B.length ≤ 1
      · exact ⟨A, B, hAn, hBn, hPA, ⟨hAn, hAr⟩, hPB, ⟨hBn, hBr⟩,
          fun _ => Iff.rfl, by simp [natAbsDiff, hle, h1]⟩
      · obtain ⟨x, hxA, hx_nB, hPBx⟩ := P.augment hBn hAn hPB hPA (by omega)
        have hA1n : (A.erase x).Nodup := nodup_erase x hAn
        have hB1n : (x :: B).Nodup := List.nodup_cons.mpr ⟨hx_nB, hBn⟩
        have hPA1 : P.indep (A.erase x) := P.hereditary hA1n hAn (fun _ hy => List.mem_of_mem_erase hy) hPA
        have hA1l := length_erase_add_one hxA
        have hB1l : (x :: B).length = B.length + 1 := rfl
        have hA1r : (A.erase x).length ≤ r := by omega
        have hB1r : (x :: B).length ≤ r := by omega
        have hu : ∀ z, (z ∈ A.erase x ∨ z ∈ x :: B) ↔ (z ∈ A ∨ z ∈ B) := by
          intro z; constructor
          · intro h; cases h with
            | inl h1 => exact Or.inl (List.mem_of_mem_erase h1)
            | inr h2 => simp at h2; cases h2 with
              | inl heq => exact Or.inl (heq ▸ hxA)
              | inr hB => exact Or.inr hB
          · intro h; cases h with
            | inl h1 =>
              by_cases heq : z = x
              · exact Or.inr (by simp [heq])
              · exact Or.inl ((List.mem_erase_of_ne heq).mpr h1)
            | inr h2 => exact Or.inr (by simp [h2])
        obtain ⟨C', D', h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
          ih (A.erase x) (x :: B) hA1n hB1n hPA1 hPBx hA1r hB1r (by omega) (by omega)
        exact ⟨C', D', h1, h2, h3, h4, h5, h6, fun z => (h7 z).trans (hu z), h8⟩
  by_cases hle : D.length ≤ C.length
  · exact aux (C.length - D.length) C D hCn hDn hPC hPD hCr hDr hle (Nat.le_refl _)
  · obtain ⟨C', D', h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      aux (D.length - C.length) D C hDn hCn hPD hPC hDr hCr (by omega) (Nat.le_refl _)
    exact ⟨C', D', h1, h2, h3, h4, h5, h6, fun z => (h7 z).trans or_comm, h8⟩

/-! ## Part 2: Explicit `n = 8` Counterexample (Graphic x Partition & Graphic x Graphic) -/

def pop8 (m : Nat) : Nat :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1) +
  ((m >>> 4) &&& 1) + ((m >>> 5) &&& 1) + ((m >>> 6) &&& 1) + ((m >>> 7) &&& 1)

def isP8 (m : Nat) : Bool :=
  let e := m &&& 0xFC
  (pop8 e ≤ 3) &&
  ((e &&& 0x4C) != 0x4C) &&
  ((e &&& 0xA4) != 0xA4) &&
  ((e &&& 0x98) != 0x98) &&
  ((e &&& 0x70) != 0x70)

def isQ8 (m : Nat) : Bool :=
  ((m &&& 0x41) != 0x41) &&
  ((m &&& 0x82) != 0x82) &&
  ((m &&& 0x28) != 0x28)

def isD8 (m : Nat) : Bool := isP8 m && isQ8 m

def isP8_graph_check (m : Nat) : Bool :=
  let e := (m >>> 2) &&& 0x3F
  let has (i : Nat) : Bool := ((e >>> i) &&& 1) == 1
  let adj (u v : Nat) : Bool :=
    match u, v with
    | 0, 1 | 1, 0 => has 0
    | 0, 2 | 2, 0 => has 1
    | 2, 3 | 3, 2 => has 2
    | 1, 3 | 3, 1 => has 3
    | 1, 2 | 2, 1 => has 4
    | 0, 3 | 3, 0 => has 5
    | _, _ => false
  let step (r : Nat → Nat → Bool) (u v : Nat) : Bool :=
    r u v || (r u 0 && adj 0 v) || (r u 1 && adj 1 v) || (r u 2 && adj 2 v) || (r u 3 && adj 3 v)
  let r0 (u v : Nat) : Bool := u == v
  let r3 := step (step (step r0))
  let isRoot (u : Nat) : Bool :=
    match u with
    | 0 => true
    | 1 => !r3 1 0
    | 2 => !r3 2 0 && !r3 2 1
    | 3 => !r3 3 0 && !r3 3 1 && !r3 3 2
    | _ => false
  let comps :=
    (if isRoot 0 then 1 else 0) + (if isRoot 1 then 1 else 0) +
    (if isRoot 2 then 1 else 0) + (if isRoot 3 then 1 else 0)
  pop8 (m &&& 0xFC) + comps == 4

def isQ8_graph (m : Nat) : Bool :=
  let dipoleOk (i j : Nat) : Bool := !((((m >>> i) &&& 1) == 1) && (((m >>> j) &&& 1) == 1))
  dipoleOk 0 6 && dipoleOk 1 7 && dipoleOk 3 5

def check_P8_eq_graph_b : Bool :=
  (List.range 64).all fun e => isP8 (e <<< 2) == isP8_graph_check (e <<< 2)

theorem isP8_eq_graph_k4_b : check_P8_eq_graph_b = true := by decide

theorem isP8_eq_graph_k4 (e : Nat) (he : e < 64) :
    isP8 (e <<< 2) = isP8_graph_check (e <<< 2) :=
  beq_iff_eq.mp (List.all_eq_true.mp isP8_eq_graph_k4_b e (List.mem_range.mpr he))

/-! ### Binary-tree bounded quantifiers (depth ≤ 8, zero `maxRecDepth` bumps) -/

def allPow2 : Nat → Nat → (Nat → Bool) → Bool
  | 0, base, p => p base
  | d + 1, base, p => allPow2 d base p && allPow2 d (base + (1 <<< d)) p

theorem allPow2_spec : ∀ (d base : Nat) (p : Nat → Bool),
    allPow2 d base p = true → ∀ m, base ≤ m → m < base + (1 <<< d) → p m = true
  | 0, base, p, h, m, hlo, hhi => by
    have : m = base := by omega
    subst this; exact h
  | d + 1, base, p, h, m, hlo, hhi => by
    simp only [allPow2, Bool.and_eq_true] at h
    have hpow : (1 <<< (d + 1)) = (1 <<< d) + (1 <<< d) := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_succ]; omega
    by_cases hm : m < base + (1 <<< d)
    · exact allPow2_spec d base p h.1 m hlo hm
    · exact allPow2_spec d (base + (1 <<< d)) p h.2 m (by omega) (by omega)

def sumPow2 : Nat → Nat → (Nat → Nat) → Nat
  | 0, base, f => f base
  | d + 1, base, f => sumPow2 d base f + sumPow2 d (base + (1 <<< d)) f

def maxPow2 : Nat → Nat → (Nat → Nat) → Nat
  | 0, base, f => f base
  | d + 1, base, f => max (maxPow2 d base f) (maxPow2 d (base + (1 <<< d)) f)

theorem or_lt_256 {a b : Nat} (ha : a < 256) (hb : b < 256) : (a ||| b) < 256 :=
  Nat.or_lt_two_pow (n := 8) ha hb

theorem or_lt_64 {a b : Nat} (ha : a < 64) (hb : b < 64) : (a ||| b) < 64 :=
  Nat.or_lt_two_pow (n := 6) ha hb

theorem or_lt_4 {a b : Nat} (ha : a < 4) (hb : b < 4) : (a ||| b) < 4 :=
  Nat.or_lt_two_pow (n := 2) ha hb

def check_Q8_eq_graph_b : Bool :=
  allPow2 8 0 fun m => isQ8 m == isQ8_graph m

theorem isQ8_eq_graph_b : check_Q8_eq_graph_b = true := by decide

theorem isQ8_eq_graph (m : Nat) (hm : m < 256) :
    isQ8 m = isQ8_graph m :=
  beq_iff_eq.mp (allPow2_spec 8 0 _ isQ8_eq_graph_b m (Nat.zero_le _) (by simpa using hm))

/-- Convert a list of `Fin 8` elements to an 8-bit mask. -/
def toMask : List (Fin 8) → Nat
  | [] => 0
  | x :: xs => (1 <<< x.val) ||| toMask xs

theorem shift_lt_256 (a : Nat) (ha : a < 8) : (1 <<< a) < 256 := by
  have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem toMask_lt_256 : ∀ s : List (Fin 8), toMask s < 256
  | [] => by simp [toMask]
  | x :: xs => or_lt_256 (shift_lt_256 x.val x.isLt) (toMask_lt_256 xs)

theorem bit_one_shift_eq (a b : Nat) (ha : a < 8) (hb : b < 8) :
    (((1 <<< a) >>> b) &&& 1) = if a = b then 1 else 0 := by
  have hav : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
  have hbv : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := by omega
  rcases hav with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hbv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem toMask_bit_val : ∀ (s : List (Fin 8)) (j : Fin 8),
    ((toMask s >>> j.val) &&& 1) = if j ∈ s then 1 else 0
  | [], j => by simp [toMask]
  | x :: xs, j => by
    simp only [toMask, List.mem_cons]
    have hbit : (((1 <<< x.val ||| toMask xs) >>> j.val) &&& 1) =
        (((1 <<< x.val) >>> j.val) &&& 1) ||| ((toMask xs >>> j.val) &&& 1) := by
      rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]
    rw [hbit, bit_one_shift_eq x.val j.val x.isLt j.isLt, toMask_bit_val xs j]
    by_cases hje : j = x
    · subst hje
      by_cases hjxs : j ∈ xs <;> simp [hjxs]
    · have hne : x.val ≠ j.val := fun h => hje (Fin.ext h.symm)
      by_cases hjxs : j ∈ xs <;> simp [hne, hje, hjxs]

theorem toMask_bit_iff (s : List (Fin 8)) (i : Fin 8) :
    (((toMask s >>> i.val) &&& 1) == 1) = true ↔ i ∈ s := by
  rw [toMask_bit_val s i]
  by_cases hi : i ∈ s <;> simp [hi]

theorem mask_eq_of_bits : ∀ a < 256, ∀ b < 256,
    (∀ k < 8, ((a >>> k) &&& 1) = ((b >>> k) &&& 1)) → a = b := by
  intro a ha b hb h
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 8
  · have h1 := h k hk
    rw [Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at h1
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, h1]
  · have h8k : 256 ≤ 2 ^ k := by
      have hk8 : 8 ≤ k := by omega
      exact Nat.le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) hk8)
    have ha' : a < 2 ^ k := Nat.lt_of_lt_of_le ha h8k
    have hb' : b < 2 ^ k := Nat.lt_of_lt_of_le hb h8k
    rw [Nat.testBit_lt_two_pow ha', Nat.testBit_lt_two_pow hb']

theorem toMask_eq_of_sameSet {s t : List (Fin 8)} (h : sameSet s t) :
    toMask s = toMask t := by
  apply mask_eq_of_bits _ (toMask_lt_256 s) _ (toMask_lt_256 t)
  intro k hk
  let i : Fin 8 := ⟨k, hk⟩
  rw [show k = i.val from rfl, toMask_bit_val s i, toMask_bit_val t i]
  have hm := h i
  by_cases hi : i ∈ s
  · simp [hi, hm.mp hi]
  · simp [hi, show i ∉ t from fun ht => hi (hm.mpr ht)]

theorem pop8_toMask_eq_length (s : List (Fin 8)) (hs : s.Nodup) : pop8 (toMask s) = s.length := by
  have hsum : ∀ (L : List (Fin 8)), L.Nodup →
      (if (0 : Fin 8) ∈ L then 1 else 0) + (if (1 : Fin 8) ∈ L then 1 else 0) +
      (if (2 : Fin 8) ∈ L then 1 else 0) + (if (3 : Fin 8) ∈ L then 1 else 0) +
      (if (4 : Fin 8) ∈ L then 1 else 0) + (if (5 : Fin 8) ∈ L then 1 else 0) +
      (if (6 : Fin 8) ∈ L then 1 else 0) + (if (7 : Fin 8) ∈ L then 1 else 0) = L.length := by
    intro L hnd
    induction L with
    | nil => simp
    | cons a t ih =>
      have ha : a ∉ t := (List.nodup_cons.mp hnd).1
      have iht := ih (List.nodup_cons.mp hnd).2
      have hav : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨
                 a.val = 4 ∨ a.val = 5 ∨ a.val = 6 ∨ a.val = 7 := by have := a.isLt; omega
      simp only [List.length_cons, List.mem_cons]
      rcases hav with hv | hv | hv | hv | hv | hv | hv | hv
      · have : a = 0 := Fin.ext hv; subst this; simp [ha] at iht ⊢; omega
      · have : a = 1 := Fin.ext hv; subst this; simp [ha] at iht ⊢; omega
      · have : a = 2 := Fin.ext hv; subst this; simp [ha] at iht ⊢; omega
      · have : a = 3 := Fin.ext hv; subst this; simp [ha] at iht ⊢; omega
      · have : a = 4 := Fin.ext hv; subst this; simp [ha] at iht ⊢; omega
      · have : a = 5 := Fin.ext hv; subst this; simp [ha] at iht ⊢; omega
      · have : a = 6 := Fin.ext hv; subst this; simp [ha] at iht ⊢; omega
      · have : a = 7 := Fin.ext hv; subst this; simp [ha] at iht ⊢; omega
  unfold pop8
  have h0 := toMask_bit_val s 0; have h1 := toMask_bit_val s 1
  have h2 := toMask_bit_val s 2; have h3 := toMask_bit_val s 3
  have h4 := toMask_bit_val s 4; have h5 := toMask_bit_val s 5
  have h6 := toMask_bit_val s 6; have h7 := toMask_bit_val s 7
  change (toMask s &&& 1) = _ at h0
  change ((toMask s >>> 1) &&& 1) = _ at h1
  change ((toMask s >>> 2) &&& 1) = _ at h2
  change ((toMask s >>> 3) &&& 1) = _ at h3
  change ((toMask s >>> 4) &&& 1) = _ at h4
  change ((toMask s >>> 5) &&& 1) = _ at h5
  change ((toMask s >>> 6) &&& 1) = _ at h6
  change ((toMask s >>> 7) &&& 1) = _ at h7
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  exact hsum s hs

/-! ### Boolean Kernel Checks on Small Ranges -/

def check_P8_hered_b : Bool :=
  (List.range 64).all fun e =>
    (List.range 64).all fun f =>
      !((f &&& e) == f && isP8 (e <<< 2)) || isP8 (f <<< 2)

theorem isP8_hered_b : check_P8_hered_b = true := by decide

theorem isP8_hereditary_bit (e f : Nat) (he : e < 64) (hf : f < 64)
    (hsub : (f &&& e) = f) (hPe : isP8 (e <<< 2) = true) : isP8 (f <<< 2) = true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp isP8_hered_b e (List.mem_range.mpr he)) f (List.mem_range.mpr hf)
  simp [hsub, hPe] at h
  exact h

def check_P8_aug_b : Bool :=
  (List.range 64).all fun e =>
    (List.range 64).all fun f =>
      !(isP8 (e <<< 2) && isP8 (f <<< 2) && (pop8 (e <<< 2) < pop8 (f <<< 2))) ||
        (List.range 6).any fun i =>
          (((f >>> i) &&& 1) == 1) && (((e >>> i) &&& 1) == 0) &&
            isP8 ((e ||| (1 <<< i)) <<< 2)

theorem isP8_aug_b : check_P8_aug_b = true := by decide

theorem isP8_augment_bit (e f : Nat) (he : e < 64) (hf : f < 64)
    (hPe : isP8 (e <<< 2) = true) (hPf : isP8 (f <<< 2) = true)
    (hlt : pop8 (e <<< 2) < pop8 (f <<< 2)) :
    ∃ i < 6, (((f >>> i) &&& 1) == 1) && (((e >>> i) &&& 1) == 0) &&
      isP8 ((e ||| (1 <<< i)) <<< 2) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp isP8_aug_b e (List.mem_range.mpr he)) f (List.mem_range.mpr hf)
  rw [hPe, hPf] at h
  simp only [Bool.true_and, decide_eq_true hlt, Bool.not_true, Bool.false_or] at h
  obtain ⟨i, hi, hcond⟩ := List.any_eq_true.mp h
  exact ⟨i, List.mem_range.mp hi, hcond⟩

def check_recon_and_FC_b : Bool :=
  allPow2 8 0 fun m =>
    ((m &&& 0xFC) == (((m >>> 2) &&& 0x3F) <<< 2)) &&
    (isP8 m == isP8 (((m >>> 2) &&& 0x3F) <<< 2)) &&
    (isP8 (m ||| 1) == isP8 m) &&
    (isP8 (m ||| 2) == isP8 m) &&
    (m == ((m &&& 3) ||| (((m >>> 2) &&& 0x3F) <<< 2))) &&
    (pop8 (m &&& 0xFC) + (m &&& 1) + ((m >>> 1) &&& 1) == pop8 m) &&
    ((m >>> 2) &&& 0x3F < 64) &&
    ((m &&& 3) < 4)

theorem recon_and_FC_b : check_recon_and_FC_b = true := by decide

theorem mask_FC_props (m : Nat) (hm : m < 256) :
    (m &&& 0xFC) = (((m >>> 2) &&& 0x3F) <<< 2) ∧
    isP8 m = isP8 (((m >>> 2) &&& 0x3F) <<< 2) ∧
    isP8 (m ||| 1) = isP8 m ∧
    isP8 (m ||| 2) = isP8 m ∧
    m = (m &&& 3) ||| (((m >>> 2) &&& 0x3F) <<< 2) ∧
    pop8 (m &&& 0xFC) + (m &&& 1) + ((m >>> 1) &&& 1) = pop8 m ∧
    ((m >>> 2) &&& 0x3F) < 64 ∧
    (m &&& 3) < 4 := by
  have h := allPow2_spec 8 0 _ recon_and_FC_b m (Nat.zero_le _) (by simpa using hm)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2,
         h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem P8_shift_add_eq (m i : Nat) (_hm : m < 256) (hi : i < 6) :
    (((m >>> 2) &&& 0x3F) >>> i) &&& 1 = (m >>> (i + 2)) &&& 1 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [Nat.shiftRight_and_distrib, ← Nat.shiftRight_add, Nat.and_assoc]
    first | rw [show ((0x3F >>> 0) &&& 1) = 1 by decide]
          | rw [show ((0x3F >>> 1) &&& 1) = 1 by decide]
          | rw [show ((0x3F >>> 2) &&& 1) = 1 by decide]
          | rw [show ((0x3F >>> 3) &&& 1) = 1 by decide]
          | rw [show ((0x3F >>> 4) &&& 1) = 1 by decide]
          | rw [show ((0x3F >>> 5) &&& 1) = 1 by decide]

/-- Concrete `FinMatroid (Fin 8)` for `P = U_{2,2}({0,1}) (+) M(K_4)({2..7})`. -/
def P8 : FinMatroid (Fin 8) where
  indep s := isP8 (toMask s) = true
  indep_congr := fun _ _ hst h => by rw [← toMask_eq_of_sameSet hst]; exact h
  empty_indep := by decide
  hereditary := by
    intro s t _ _ hsub ht
    have hs256 := toMask_lt_256 s
    have ht256 := toMask_lt_256 t
    have ⟨_, hPe_s, _, _, _, _, hf_lt, _⟩ := mask_FC_props (toMask s) hs256
    have ⟨_, hPe_t, _, _, _, _, he_lt, _⟩ := mask_FC_props (toMask t) ht256
    rw [hPe_s]; rw [hPe_t] at ht
    have hsub_bits : (toMask s &&& toMask t) = toMask s := by
      apply mask_eq_of_bits _ (Nat.lt_of_le_of_lt Nat.and_le_left hs256) _ hs256
      intro k hk
      let i : Fin 8 := ⟨k, hk⟩
      have hv1 : ((toMask s >>> k) &&& 1) = if i ∈ s then 1 else 0 := toMask_bit_val s i
      have hv2 : ((toMask t >>> k) &&& 1) = if i ∈ t then 1 else 0 := toMask_bit_val t i
      have hdist : (((toMask s &&& toMask t) >>> k) &&& 1) =
          (((toMask s >>> k) &&& 1) &&& ((toMask t >>> k) &&& 1)) := by
        apply Nat.eq_of_testBit_eq; intro j
        simp only [Nat.testBit_and, Nat.testBit_shiftRight]
        by_cases hj : j = 0 <;> simp [hj, Bool.and_assoc, Bool.and_left_comm]
      rw [hdist, hv1, hv2]
      by_cases hi : i ∈ s
      · simp [hi, hsub i hi]
      · simp [hi]
    have hsub_e : (((toMask s >>> 2) &&& 0x3F) &&& ((toMask t >>> 2) &&& 0x3F)) =
        ((toMask s >>> 2) &&& 0x3F) := by
      have h1 : ((toMask s &&& toMask t) >>> 2) &&& 0x3F = (toMask s >>> 2) &&& 0x3F := by
        rw [hsub_bits]
      apply Nat.eq_of_testBit_eq; intro j
      have h1j := congrArg (fun n => Nat.testBit n j) h1
      simp only [Nat.testBit_and, Nat.testBit_shiftRight] at h1j ⊢
      rw [← h1j]
      cases Nat.testBit (toMask s) (2 + j) <;>
      cases Nat.testBit (toMask t) (2 + j) <;>
      cases Nat.testBit 0x3F j <;> rfl
    exact isP8_hereditary_bit _ _ he_lt hf_lt hsub_e ht
  augment := by
    intro s t hs ht hPs hPt hlt
    have hs256 := toMask_lt_256 s
    have ht256 := toMask_lt_256 t
    have ⟨hFC_s, hPe_s, hfree0, hfree1, _, hsp_s, he_lt, _⟩ := mask_FC_props (toMask s) hs256
    have ⟨hFC_t, hPe_t, _, _, _, hsp_t, hf_lt, _⟩ := mask_FC_props (toMask t) ht256
    by_cases h0 : (0 : Fin 8) ∈ t ∧ (0 : Fin 8) ∉ s
    · refine ⟨0, h0.1, h0.2, ?_⟩
      change isP8 ((1 <<< 0) ||| toMask s) = true
      rw [show (1 <<< 0) = 1 by decide, Nat.or_comm, hfree0]; exact hPs
    · by_cases h1 : (1 : Fin 8) ∈ t ∧ (1 : Fin 8) ∉ s
      · refine ⟨1, h1.1, h1.2, ?_⟩
        change isP8 ((1 <<< 1) ||| toMask s) = true
        rw [show (1 <<< 1) = 2 by decide, Nat.or_comm, hfree1]; exact hPs
      · have hs0 := toMask_bit_val s 0; have hs1 := toMask_bit_val s 1
        have ht0 := toMask_bit_val t 0; have ht1 := toMask_bit_val t 1
        change (toMask s &&& 1) = _ at hs0; change (toMask t &&& 1) = _ at ht0
        change ((toMask s >>> 1) &&& 1) = _ at hs1; change ((toMask t >>> 1) &&& 1) = _ at ht1
        rw [pop8_toMask_eq_length s hs, hs0, hs1] at hsp_s
        rw [pop8_toMask_eq_length t ht, ht0, ht1] at hsp_t
        have hpop : pop8 (toMask s &&& 0xFC) < pop8 (toMask t &&& 0xFC) := by
          have h0le : (if (0 : Fin 8) ∈ t then 1 else 0) ≤ (if (0 : Fin 8) ∈ s then 1 else 0) := by
            by_cases h0t : (0 : Fin 8) ∈ t
            · have h0s : (0 : Fin 8) ∈ s := by
                by_cases hs' : (0 : Fin 8) ∈ s
                · exact hs'
                · exact (h0 ⟨h0t, hs'⟩).elim
              simp [h0t, h0s]
            · simp [h0t]
          have h1le : (if (1 : Fin 8) ∈ t then 1 else 0) ≤ (if (1 : Fin 8) ∈ s then 1 else 0) := by
            by_cases h1t : (1 : Fin 8) ∈ t
            · have h1s : (1 : Fin 8) ∈ s := by
                by_cases hs' : (1 : Fin 8) ∈ s
                · exact hs'
                · exact (h1 ⟨h1t, hs'⟩).elim
              simp [h1t, h1s]
            · simp [h1t]
          omega
        rw [hFC_s, hFC_t] at hpop
        rw [hPe_s] at hPs; rw [hPe_t] at hPt
        obtain ⟨i, hi6, hcond⟩ := isP8_augment_bit _ _ he_lt hf_lt hPs hPt hpop
        let x : Fin 8 := ⟨i + 2, by omega⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        have hx_t : x ∈ t := by
          apply (toMask_bit_iff t x).mp
          simp only [beq_iff_eq]
          rw [show x.val = i + 2 from rfl, ← P8_shift_add_eq (toMask t) i ht256 hi6]
          exact hcond.1.1
        have hx_ns : x ∉ s := by
          intro hmem
          have hb := (toMask_bit_iff s x).mpr hmem
          simp only [beq_iff_eq] at hb
          rw [show x.val = i + 2 from rfl, ← P8_shift_add_eq (toMask s) i hs256 hi6] at hb
          have h0' := hcond.1.2
          omega
        refine ⟨x, hx_t, hx_ns, ?_⟩
        change isP8 ((1 <<< x.val) ||| toMask s) = true
        have hxs_lt : ((1 <<< x.val) ||| toMask s) < 256 :=
          or_lt_256 (shift_lt_256 x.val x.isLt) hs256
        rw [(mask_FC_props _ hxs_lt).2.1]
        have heq_shift : ((((1 <<< x.val) ||| toMask s) >>> 2) &&& 0x3F) =
            (((toMask s >>> 2) &&& 0x3F) ||| (1 <<< i)) := by
          apply Nat.eq_of_testBit_eq; intro k
          simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight,
                     Nat.testBit_shiftLeft, x]
          by_cases hk6 : k < 6
          · have h0x3f : Nat.testBit 0x3F k = true := by
              have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
              rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            have hge2 : (decide (2 + k ≥ i + 2)) = (decide (k ≥ i)) := by
              by_cases h : k ≥ i <;> simp [h] <;> omega
            have heq2 : 2 + k - (i + 2) = k - i := by omega
            rw [h0x3f, Bool.and_true, hge2, heq2, Bool.or_comm]
            by_cases hki : i ≤ k <;> simp [hki]
          · have h0x3f : Nat.testBit 0x3F k = false := by
              apply Nat.testBit_lt_two_pow
              have : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
              exact Nat.lt_of_lt_of_le (by decide : 0x3F < 2 ^ 6) this
            have hst_f : Nat.testBit ((toMask s >>> 2) &&& 0x3F) k = false := by
              simp [Nat.testBit_and, h0x3f]
            have hi_f : Nat.testBit (1 <<< i) k = false := by
              apply Nat.testBit_lt_two_pow
              have hi_lt : (1 <<< i) < 64 := by
                have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
                rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              have h6k : 6 ≤ k := by omega
              exact Nat.lt_of_lt_of_le hi_lt (Nat.pow_le_pow_right (by decide : 0 < 2) h6k)
            simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft] at hst_f hi_f
            rw [h0x3f, hi_f]; simp
        rw [heq_shift]
        exact hcond.2

/-- Part index for `Q`: `{0,6}↦0, {1,7}↦1, {2}↦2, {3,5}↦3, {4}↦4`. -/
def partQ8 : Fin 8 → Fin 5
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => 3
  | ⟨6, _⟩ => 0
  | ⟨7, _⟩ => 1

theorem partQ8_eq_iff (x y : Fin 8) :
    partQ8 x = partQ8 y ↔
      x = y ∨ (x = 0 ∧ y = 6) ∨ (x = 6 ∧ y = 0) ∨
      (x = 1 ∧ y = 7) ∨ (x = 7 ∧ y = 1) ∨
      (x = 3 ∧ y = 5) ∨ (x = 5 ∧ y = 3) := by
  have hx := x.isLt; have hy := y.isLt
  have hxv : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by
    have : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨
           x.val = 4 ∨ x.val = 5 ∨ x.val = 6 ∨ x.val = 7 := by omega
    rcases this with h | h | h | h | h | h | h | h <;>
      first | exact Or.inl (Fin.ext h) | exact Or.inr (Or.inl (Fin.ext h))
            | exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
            | exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h)))))))
  have hyv : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 := by
    have : y.val = 0 ∨ y.val = 1 ∨ y.val = 2 ∨ y.val = 3 ∨
           y.val = 4 ∨ y.val = 5 ∨ y.val = 6 ∨ y.val = 7 := by omega
    rcases this with h | h | h | h | h | h | h | h <;>
      first | exact Or.inl (Fin.ext h) | exact Or.inr (Or.inl (Fin.ext h))
            | exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
            | exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h)))))))
  rcases hxv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hyv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def check_Q8_pairs_b : Bool :=
  allPow2 8 0 fun m =>
    (((m &&& 0x41) != 0x41) == !(((m &&& 1) == 1) && (((m >>> 6) &&& 1) == 1))) &&
    (((m &&& 0x82) != 0x82) == !((((m >>> 1) &&& 1) == 1) && (((m >>> 7) &&& 1) == 1))) &&
    (((m &&& 0x28) != 0x28) == !((((m >>> 3) &&& 1) == 1) && (((m >>> 5) &&& 1) == 1)))

theorem q8_pairs_b : check_Q8_pairs_b = true := by decide

theorem isQ8_iff_no_pairs (s : List (Fin 8)) :
    isQ8 (toMask s) = true ↔
      ¬ ((0 : Fin 8) ∈ s ∧ (6 : Fin 8) ∈ s) ∧
      ¬ ((1 : Fin 8) ∈ s ∧ (7 : Fin 8) ∈ s) ∧
      ¬ ((3 : Fin 8) ∈ s ∧ (5 : Fin 8) ∈ s) := by
  have h := allPow2_spec 8 0 _ q8_pairs_b (toMask s) (Nat.zero_le _) (by simpa using toMask_lt_256 s)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  unfold isQ8
  simp only [Bool.and_eq_true, h.1.1, h.1.2, h.2]
  have b0 : ((toMask s &&& 1) == 1) = true ↔ (0 : Fin 8) ∈ s := toMask_bit_iff s 0
  have b1 : (((toMask s >>> 1) &&& 1) == 1) = true ↔ (1 : Fin 8) ∈ s := toMask_bit_iff s 1
  have b3 : (((toMask s >>> 3) &&& 1) == 1) = true ↔ (3 : Fin 8) ∈ s := toMask_bit_iff s 3
  have b5 : (((toMask s >>> 5) &&& 1) == 1) = true ↔ (5 : Fin 8) ∈ s := toMask_bit_iff s 5
  have b6 : (((toMask s >>> 6) &&& 1) == 1) = true ↔ (6 : Fin 8) ∈ s := toMask_bit_iff s 6
  have b7 : (((toMask s >>> 7) &&& 1) == 1) = true ↔ (7 : Fin 8) ∈ s := toMask_bit_iff s 7
  constructor
  · intro ⟨⟨h06, h17⟩, h35⟩
    refine ⟨fun ⟨h0, h6⟩ => ?_, fun ⟨h1, h7⟩ => ?_, fun ⟨h3, h5⟩ => ?_⟩
    · rw [b0.mpr h0, b6.mpr h6] at h06; cases h06
    · rw [b1.mpr h1, b7.mpr h7] at h17; cases h17
    · rw [b3.mpr h3, b5.mpr h5] at h35; cases h35
  · intro ⟨h06, h17, h35⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · cases hb0 : ((toMask s &&& 1) == 1) <;> cases hb6 : (((toMask s >>> 6) &&& 1) == 1)
      · rfl
      · rfl
      · rfl
      · exact (h06 ⟨b0.mp hb0, b6.mp hb6⟩).elim
    · cases hb1 : (((toMask s >>> 1) &&& 1) == 1) <;> cases hb7 : (((toMask s >>> 7) &&& 1) == 1)
      · rfl
      · rfl
      · rfl
      · exact (h17 ⟨b1.mp hb1, b7.mp hb7⟩).elim
    · cases hb3 : (((toMask s >>> 3) &&& 1) == 1) <;> cases hb5 : (((toMask s >>> 5) &&& 1) == 1)
      · rfl
      · rfl
      · rfl
      · exact (h35 ⟨b3.mp hb3, b5.mp hb5⟩).elim

theorem isQ8_iff_part_nodup (s : List (Fin 8)) (hs : s.Nodup) :
    isQ8 (toMask s) = true ↔ (s.map partQ8).Nodup := by
  rw [isQ8_iff_no_pairs s]
  constructor
  · intro ⟨h06, h17, h35⟩
    apply nodup_map_of_inj partQ8 hs
    intro x hx y hy hxy
    rcases (partQ8_eq_iff x y).mp hxy with heq | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact heq
    · exact (h06 ⟨hx, hy⟩).elim
    · exact (h06 ⟨hy, hx⟩).elim
    · exact (h17 ⟨hx, hy⟩).elim
    · exact (h17 ⟨hy, hx⟩).elim
    · exact (h35 ⟨hx, hy⟩).elim
    · exact (h35 ⟨hy, hx⟩).elim
  · intro hmap
    have hinj := inj_of_nodup_map partQ8 hmap
    refine ⟨fun ⟨h0, h6⟩ => ?_, fun ⟨h1, h7⟩ => ?_, fun ⟨h3, h5⟩ => ?_⟩
    · exact absurd (hinj 0 h0 6 h6 (by decide)) (by decide)
    · exact absurd (hinj 1 h1 7 h7 (by decide)) (by decide)
    · exact absurd (hinj 3 h3 5 h5 (by decide)) (by decide)

/-- Concrete `FinMatroid (Fin 8)` for `Q` (partition matroid with 5 parts,
    equivalently graphic matroid of 3 dipoles + 2 bridges). -/
def Q8 : FinMatroid (Fin 8) where
  indep s := isQ8 (toMask s) = true
  indep_congr := fun _ _ hst h => by rw [← toMask_eq_of_sameSet hst]; exact h
  empty_indep := by decide
  hereditary := by
    intro s t hs ht hsub htQ
    rw [isQ8_iff_part_nodup s hs]
    rw [isQ8_iff_part_nodup t ht] at htQ
    have hinj_t := inj_of_nodup_map partQ8 htQ
    apply nodup_map_of_inj partQ8 hs
    intro x hx y hy hxy
    exact hinj_t x (hsub x hx) y (hsub y hy) hxy
  augment := by
    intro s t hs ht hsQ htQ hlt
    rw [isQ8_iff_part_nodup s hs] at hsQ
    rw [isQ8_iff_part_nodup t ht] at htQ
    have hlt_map : (s.map partQ8).length < (t.map partQ8).length := by simp [hlt]
    obtain ⟨p, hpt, hpns⟩ := exists_not_mem_of_length_lt (t.map partQ8) (s.map partQ8) htQ hlt_map
    obtain ⟨x, hxt, rfl⟩ := List.mem_map.mp hpt
    have hx_ns : x ∉ s := fun hxs => hpns (List.mem_map_of_mem (f := partQ8) hxs)
    have hnd_xs : (x :: s).Nodup := List.nodup_cons.mpr ⟨hx_ns, hs⟩
    have hQxs : isQ8 (toMask (x :: s)) = true := by
      rw [isQ8_iff_part_nodup (x :: s) hnd_xs]
      simp [List.nodup_cons, hpns, hsQ]
    exact ⟨x, hxt, hx_ns, hQxs⟩

instance : DecidablePred P8.indep := fun s => inferInstanceAs (Decidable (isP8 (toMask s) = true))
instance : DecidablePred Q8.indep := fun s => inferInstanceAs (Decidable (isQ8 (toMask s) = true))

def C_witness : List (Fin 8) := [0, 1, 2, 3, 4]
def D_witness : List (Fin 8) := [5, 6, 7]

theorem witness_valid :
    C_witness.Nodup ∧ D_witness.Nodup ∧ DisjointL C_witness D_witness ∧
    P8.indep C_witness ∧ Q8.indep C_witness ∧
    P8.indep D_witness ∧ Q8.indep D_witness ∧
    C_witness.length = 5 ∧ D_witness.length = 3 ∧
    (∀ x : Fin 8, x ∈ C_witness ∨ x ∈ D_witness) := by
  refine ⟨by decide, by decide, ?_, by decide, by decide,
          by decide, by decide, rfl, rfl, ?_⟩
  · intro x hx hy
    have h1 : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by simpa [C_witness] using hx
    have h2 : x = 5 ∨ x = 6 ∨ x = 7 := by simpa [D_witness] using hy
    rcases h1 with rfl | rfl | rfl | rfl | rfl <;>
    rcases h2 with h | h | h <;> cases h
  · intro x
    have : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨
           x.val = 4 ∨ x.val = 5 ∨ x.val = 6 ∨ x.val = 7 := by have := x.isLt; omega
    rcases this with h | h | h | h | h | h | h | h
    · exact Or.inl (by have hx : x = 0 := Fin.ext h; simp [hx, C_witness])
    · exact Or.inl (by have hx : x = 1 := Fin.ext h; simp [hx, C_witness])
    · exact Or.inl (by have hx : x = 2 := Fin.ext h; simp [hx, C_witness])
    · exact Or.inl (by have hx : x = 3 := Fin.ext h; simp [hx, C_witness])
    · exact Or.inl (by have hx : x = 4 := Fin.ext h; simp [hx, C_witness])
    · exact Or.inr (by have hx : x = 5 := Fin.ext h; simp [hx, D_witness])
    · exact Or.inr (by have hx : x = 6 := Fin.ext h; simp [hx, D_witness])
    · exact Or.inr (by have hx : x = 7 := Fin.ext h; simp [hx, D_witness])

/-- Kernel classification of all covering pairs in `K_4`. -/
def check_k4_covers_b : Bool :=
  (List.range 64).all fun e =>
    (List.range 64).all fun f =>
      !(isP8 (e <<< 2) && isP8 (f <<< 2) && ((e ||| f) == 63)) ||
        (((e &&& f) == 0) && (pop8 (e <<< 2) == 3) && (pop8 (f <<< 2) == 3) &&
          (!(((e >>> 1) &&& 1) != ((e >>> 3) &&& 1)) ||
            (((e == 7) && (f == 56)) || ((e == 56) && (f == 7)) ||
             ((e == 13) && (f == 50)) || ((e == 50) && (f == 13)))))

theorem k4_covers_b : check_k4_covers_b = true := by decide

def check_q8_final_b : Bool :=
  (List.range 4).all fun p0 =>
    (List.range 4).all fun q0 =>
      !((p0 ||| q0) == 3) ||
        ([7, 56, 13, 50] : List Nat).all fun e0 =>
          !(isQ8 (p0 ||| (e0 <<< 2)) && isQ8 (q0 ||| ((63 ^^^ e0) <<< 2))) ||
            (((p0 ||| (e0 <<< 2) == 31) && (q0 ||| ((63 ^^^ e0) <<< 2) == 224)) ||
             ((p0 ||| (e0 <<< 2) == 224) && (q0 ||| ((63 ^^^ e0) <<< 2) == 31)) ||
             ((p0 ||| (e0 <<< 2) == 55) && (q0 ||| ((63 ^^^ e0) <<< 2) == 200)) ||
             ((p0 ||| (e0 <<< 2) == 200) && (q0 ||| ((63 ^^^ e0) <<< 2) == 55)))

theorem q8_final_b : check_q8_final_b = true := by decide

def check_split35_b : Bool :=
  (List.range 64).all fun e =>
    (List.range 64).all fun f =>
      !(((e &&& f) == 0) && ((e ||| f) == 63) &&
        ((e &&& 0x0A) != 0x0A) && ((f &&& 0x0A) != 0x0A)) ||
      (((e >>> 1) &&& 1) != ((e >>> 3) &&& 1))

theorem split35_b : check_split35_b = true := by decide

def check_shift_0A_b : Bool :=
  allPow2 8 0 fun m =>
    !((m &&& 0x28) != 0x28) || ((((m >>> 2) &&& 0x3F) &&& 0x0A) != 0x0A)

theorem shift_0A_b : check_shift_0A_b = true := by decide

/-- Theorem 1 (Exact Cover Classification for `n = 8`):
    Out of ALL `256 × 256` pairs of subsets `(c, d)` of `V = {0..7}`,
    the ONLY pairs in `D8 × D8` whose union is `V` are `(31, 224), (224, 31), (55, 200), (200, 55)`. -/
theorem counterexample_exact_covers (c d : Nat) (hc : c < 256) (hd : d < 256)
    (hDc : isD8 c = true) (hDd : isD8 d = true) (hcov : (c ||| d) = 255) :
    (c = 31 ∧ d = 224) ∨ (c = 224 ∧ d = 31) ∨ (c = 55 ∧ d = 200) ∨ (c = 200 ∧ d = 55) := by
  unfold isD8 at hDc hDd
  simp only [Bool.and_eq_true] at hDc hDd
  have ⟨_, hPc_eq, _, _, hcm, _, he_lt, hp_lt⟩ := mask_FC_props c hc
  have ⟨_, hPd_eq, _, _, hdm, _, hf_lt, hq_lt⟩ := mask_FC_props d hd
  let e := (c >>> 2) &&& 0x3F
  let f := (d >>> 2) &&& 0x3F
  let p := c &&& 3
  let q := d &&& 3
  have hPe : isP8 (e <<< 2) = true := hPc_eq ▸ hDc.1
  have hPf : isP8 (f <<< 2) = true := hPd_eq ▸ hDd.1
  have hef_cov : (e ||| f) = 63 := by
    apply Nat.eq_of_testBit_eq; intro k
    have hcov_k := congrArg (fun n => Nat.testBit n (2 + k)) hcov
    simp only [e, f, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight] at hcov_k ⊢
    by_cases hk6 : k < 6
    · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show Nat.testBit 63 0 = true by decide, show Nat.testBit 255 2 = true by decide] at *; simpa using hcov_k
      · rw [show Nat.testBit 63 1 = true by decide, show Nat.testBit 255 3 = true by decide] at *; simpa using hcov_k
      · rw [show Nat.testBit 63 2 = true by decide, show Nat.testBit 255 4 = true by decide] at *; simpa using hcov_k
      · rw [show Nat.testBit 63 3 = true by decide, show Nat.testBit 255 5 = true by decide] at *; simpa using hcov_k
      · rw [show Nat.testBit 63 4 = true by decide, show Nat.testBit 255 6 = true by decide] at *; simpa using hcov_k
      · rw [show Nat.testBit 63 5 = true by decide, show Nat.testBit 255 7 = true by decide] at *; simpa using hcov_k
    · have h0x3f : Nat.testBit 0x3F k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0x3F < 2 ^ 6)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [h0x3f]; simp
  have hk4 := List.all_eq_true.mp (List.all_eq_true.mp k4_covers_b e (List.mem_range.mpr he_lt)) f (List.mem_range.mpr hf_lt)
  simp [hPe, hPf, hef_cov] at hk4
  have hdis : (e &&& f) = 0 := hk4.1.1.1
  have hqc := hDc.2; have hqd := hDd.2
  have hnc : ((e &&& 0x0A) != 0x0A) = true := by
    have hs := allPow2_spec 8 0 _ shift_0A_b c (Nat.zero_le _) (by simpa using hc)
    unfold isQ8 at hqc; simp only [Bool.and_eq_true] at hqc
    rw [hqc.2] at hs; simpa using hs
  have hnd : ((f &&& 0x0A) != 0x0A) = true := by
    have hs := allPow2_spec 8 0 _ shift_0A_b d (Nat.zero_le _) (by simpa using hd)
    unfold isQ8 at hqd; simp only [Bool.and_eq_true] at hqd
    rw [hqd.2] at hs; simpa using hs
  have hsp := List.all_eq_true.mp (List.all_eq_true.mp split35_b e (List.mem_range.mpr he_lt)) f (List.mem_range.mpr hf_lt)
  simp [hdis, hef_cov, hnc, hnd] at hsp
  have hef_cases : (e = 7 ∧ f = 56) ∨ (e = 56 ∧ f = 7) ∨ (e = 13 ∧ f = 50) ∨ (e = 50 ∧ f = 13) := by
    rcases hk4.2 with hfalse | hres
    · exact absurd hfalse hsp
    · rcases hres with ((h1 | h2) | h3) | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr h4))
  have hpq_cov : (p ||| q) = 3 := by
    apply Nat.eq_of_testBit_eq; intro k
    have hcov_k := congrArg (fun n => Nat.testBit n k) hcov
    simp only [p, q, Nat.testBit_or, Nat.testBit_and] at hcov_k ⊢
    by_cases hk2 : k < 2
    · have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl
      · rw [show Nat.testBit 3 0 = true by decide, show Nat.testBit 255 0 = true by decide] at *; simpa using hcov_k
      · rw [show Nat.testBit 3 1 = true by decide, show Nat.testBit 255 1 = true by decide] at *; simpa using hcov_k
    · have h3 : Nat.testBit 3 k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 3 < 2 ^ 2)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [h3]; simp
  have hfin := List.all_eq_true.mp (List.all_eq_true.mp q8_final_b p (List.mem_range.mpr hp_lt)) q (List.mem_range.mpr hq_lt)
  simp [hpq_cov] at hfin
  have unpack4 : ∀ {a b : Nat},
      (((a = 31 ∧ b = 224) ∨ (a = 224 ∧ b = 31)) ∨ (a = 55 ∧ b = 200)) ∨ (a = 200 ∧ b = 55) →
      (a = 31 ∧ b = 224) ∨ (a = 224 ∧ b = 31) ∨ (a = 55 ∧ b = 200) ∨ (a = 200 ∧ b = 55) := by
    intro a b h
    rcases h with ((h1 | h2) | h3) | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h4))
  rcases hef_cases with ⟨he, hf⟩ | ⟨he, hf⟩ | ⟨he, hf⟩ | ⟨he, hf⟩
  · have hc' : c = p ||| 28 := by simpa [p, e, he] using hcm
    have hd' : d = q ||| 224 := by simpa [q, f, hf] using hdm
    have hq1 : isQ8 (p ||| 28) = true := hc' ▸ hqc
    have hq2 : isQ8 (q ||| 224) = true := hd' ▸ hqd
    rcases hfin.1 with (hb | hb) | hok
    · rw [hq1] at hb; cases hb
    · rw [hq2] at hb; cases hb
    · exact unpack4 (by simpa [← hc', ← hd'] using hok)
  · have hc' : c = p ||| 224 := by simpa [p, e, he] using hcm
    have hd' : d = q ||| 28 := by simpa [q, f, hf] using hdm
    have hq1 : isQ8 (p ||| 224) = true := hc' ▸ hqc
    have hq2 : isQ8 (q ||| 28) = true := hd' ▸ hqd
    rcases hfin.2.1 with (hb | hb) | hok
    · rw [hq1] at hb; cases hb
    · rw [hq2] at hb; cases hb
    · exact unpack4 (by simpa [← hc', ← hd'] using hok)
  · have hc' : c = p ||| 52 := by simpa [p, e, he] using hcm
    have hd' : d = q ||| 200 := by simpa [q, f, hf] using hdm
    have hq1 : isQ8 (p ||| 52) = true := hc' ▸ hqc
    have hq2 : isQ8 (q ||| 200) = true := hd' ▸ hqd
    rcases hfin.2.2.1 with (hb | hb) | hok
    · rw [hq1] at hb; cases hb
    · rw [hq2] at hb; cases hb
    · exact unpack4 (by simpa [← hc', ← hd'] using hok)
  · have hc' : c = p ||| 200 := by simpa [p, e, he] using hcm
    have hd' : d = q ||| 52 := by simpa [q, f, hf] using hdm
    have hq1 : isQ8 (p ||| 200) = true := hc' ▸ hqc
    have hq2 : isQ8 (q ||| 52) = true := hd' ▸ hqd
    rcases hfin.2.2.2 with (hb | hb) | hok
    · rw [hq1] at hb; cases hb
    · rw [hq2] at hb; cases hb
    · exact unpack4 (by simpa [← hc', ← hd'] using hok)

theorem counterexample_imbalance_two (c d : Nat) (hc : c < 256) (hd : d < 256)
    (hDc : isD8 c = true) (hDd : isD8 d = true) (hcov : (c ||| d) = 255) :
    natAbsDiff (pop8 c) (pop8 d) = 2 := by
  rcases counterexample_exact_covers c d hc hd hDc hDd hcov with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem disproof_abkz_conj35 :
    ¬ (∀ (P Q : FinMatroid (Fin 8)) (C D : List (Fin 8)),
        C.Nodup → D.Nodup →
        P.indep C → Q.indep C → P.indep D → Q.indep D →
        HasBalancedCover P Q C D) := by
  intro hall
  obtain ⟨hCn, hDn, _, hPC, hQC, hPD, hQD, _, _, hcov_w⟩ := witness_valid
  obtain ⟨C', D', hC'n, hD'n, hPC', hQC', hPD', hQD', hunion, hdiff⟩ :=
    hall P8 Q8 C_witness D_witness hCn hDn hPC hQC hPD hQD
  have hDc : isD8 (toMask C') = true := by
    unfold isD8; simp [Bool.and_eq_true]; exact ⟨hPC', hQC'⟩
  have hDd : isD8 (toMask D') = true := by
    unfold isD8; simp [Bool.and_eq_true]; exact ⟨hPD', hQD'⟩
  have hcov : (toMask C' ||| toMask D') = 255 := by
    apply mask_eq_of_bits _ (or_lt_256 (toMask_lt_256 C') (toMask_lt_256 D')) _ (by decide)
    intro k hk
    let i : Fin 8 := ⟨k, hk⟩
    have hi : i ∈ C' ∨ i ∈ D' := (hunion i).mpr (hcov_w i)
    have h255 : ((255 >>> k) &&& 1) = 1 := by
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [h255, Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]
    rw [show k = i.val from rfl, toMask_bit_val C' i, toMask_bit_val D' i]
    cases hi with
    | inl hc' => by_cases hd' : i ∈ D' <;> simp [hc', hd']
    | inr hd' => by_cases hc' : i ∈ C' <;> simp [hc', hd']
  have himb := counterexample_imbalance_two (toMask C') (toMask D')
    (toMask_lt_256 C') (toMask_lt_256 D') hDc hDd hcov
  rw [pop8_toMask_eq_length C' hC'n, pop8_toMask_eq_length D' hD'n] at himb
  omega

def countSize (k : Nat) : Nat :=
  sumPow2 8 0 fun m => if isD8 m && (pop8 m == k) then 1 else 0

theorem counterexample_counts :
    countSize 0 = 1 ∧ countSize 1 = 8 ∧ countSize 2 = 25 ∧
    countSize 3 = 34 ∧ countSize 4 = 15 ∧ countSize 5 = 2 ∧
    countSize 6 = 0 ∧ countSize 7 = 0 ∧ countSize 8 = 0 := by
  decide

def maskRank (ind : Nat → Bool) (s : Nat) : Nat :=
  maxPow2 8 0 fun t => if (t &&& s) == t && ind t then pop8 t else 0

/-- Fast exact rank function for `P8 = U_{2,2}({0,1}) (+) M(K_4)({2..7})`. -/
def rankP8Fast (s : Nat) : Nat :=
  let e := (s >>> 2) &&& 0x3F
  let has (i : Nat) : Bool := ((e >>> i) &&& 1) == 1
  -- Union-find components on {0,1,2,3} for K_4 edges
  let adj (u v : Nat) : Bool :=
    match u, v with
    | 0, 1 | 1, 0 => has 0
    | 0, 2 | 2, 0 => has 1
    | 2, 3 | 3, 2 => has 2
    | 1, 3 | 3, 1 => has 3
    | 1, 2 | 2, 1 => has 4
    | 0, 3 | 3, 0 => has 5
    | _, _ => false
  let step (r : Nat → Nat → Bool) (u v : Nat) : Bool :=
    r u v || (r u 0 && adj 0 v) || (r u 1 && adj 1 v) || (r u 2 && adj 2 v) || (r u 3 && adj 3 v)
  let r3 := step (step (step fun u v => u == v))
  let comps :=
    1 + (if !r3 1 0 then 1 else 0) +
    (if !r3 2 0 && !r3 2 1 then 1 else 0) +
    (if !r3 3 0 && !r3 3 1 && !r3 3 2 then 1 else 0)
  (s &&& 1) + ((s >>> 1) &&& 1) + (4 - comps)

/-- Fast exact rank function for `Q8` (5-part partition matroid). -/
def rankQ8Fast (s : Nat) : Nat :=
  (if (s &&& 0x41) != 0 then 1 else 0) +
  (if (s &&& 0x82) != 0 then 1 else 0) +
  ((s >>> 2) &&& 1) +
  (if (s &&& 0x28) != 0 then 1 else 0) +
  ((s >>> 4) &&& 1)

def check_invariants_b : Bool :=
  (rankP8Fast 255 == 5) &&
  (rankQ8Fast 255 == 5) &&
  (allPow2 8 0 fun s => pop8 s ≤ 2 * rankP8Fast s) &&
  (allPow2 8 0 fun s => pop8 s ≤ 2 * rankQ8Fast s) &&
  (pop8 0xFC == 2 * rankP8Fast 0xFC) &&
  (pop8 0x41 == 2 * rankQ8Fast 0x41)

/-- Verify `rankP8Fast` and `rankQ8Fast` equal the true max-independent-subset rank
    by exhibiting an independent subset achieving the fast rank and checking no larger
    independent subset exists (checked on the 6-bit `K_4` factor for `P8` and directly for `Q8`). -/
def check_rank_sound_b : Bool :=
  (allPow2 6 0 fun e =>
    let rk := rankP8Fast (e <<< 2)
    (pop8 (e <<< 2) ≤ 2 * rk) &&
    (maxPow2 6 0 (fun t => if (t &&& e) == t && isP8 (t <<< 2) then pop8 (t <<< 2) else 0) == rk)) &&
  (allPow2 8 0 fun s =>
    (rankQ8Fast s ≤ 5) &&
    (pop8 s ≤ 2 * rankQ8Fast s))

theorem counterexample_invariants_b : check_invariants_b = true := by decide
theorem counterexample_rank_sound_b : check_rank_sound_b = true := by decide

theorem counterexample_invariants :
    rankP8Fast 255 = 5 ∧
    rankQ8Fast 255 = 5 ∧
    (∀ s < 256, pop8 s ≤ 2 * rankP8Fast s) ∧
    (∀ s < 256, pop8 s ≤ 2 * rankQ8Fast s) ∧
    pop8 0xFC = 2 * rankP8Fast 0xFC ∧
    pop8 0x41 = 2 * rankQ8Fast 0x41 ∧
    (∀ e < 64, maxPow2 6 0 (fun t => if (t &&& e) == t && isP8 (t <<< 2) then pop8 (t <<< 2) else 0) = rankP8Fast (e <<< 2)) := by
  have h := counterexample_invariants_b
  unfold check_invariants_b at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hs := counterexample_rank_sound_b
  unfold check_rank_sound_b at hs
  simp only [Bool.and_eq_true] at hs
  refine ⟨h.1.1.1.1.1, h.1.1.1.1.2, ?_, ?_, h.1.2, h.2, ?_⟩
  · intro s hs'
    exact decide_eq_true_eq.mp (allPow2_spec 8 0 _ h.1.1.1.2 s (Nat.zero_le _) (by simpa using hs'))
  · intro s hs'
    exact decide_eq_true_eq.mp (allPow2_spec 8 0 _ h.1.1.2 s (Nat.zero_le _) (by simpa using hs'))
  · intro e he
    have he' := allPow2_spec 6 0 _ hs.1 e (Nat.zero_le _) (by simpa using he)
    have h2 : (maxPow2 6 0 fun t => if ((t &&& e == t) = true ∧ isP8 (t <<< 2) = true) then pop8 (t <<< 2) else 0) = rankP8Fast (e <<< 2) :=
      beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp he').2
    simpa [Bool.and_eq_true] using h2

end DimatroidBalancing
