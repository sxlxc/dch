module

public import DCH.Kinetic.LayerDelete

/-! A successful deletion pays for every changed part of the same epoch
potential used by insertion and forward queries. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Tournament Rebuild

theorem rank_reserve_congr {ι K} (f : K → ℕ) (a b : ι → K) (eq : ∀ i, f (a i) = f (b i))
    (bs : Buckets ι) (d : ℕ) : reserve f d (rankData a bs) = reserve f d (rankData b bs) := by
  induction bs generalizing d with
  | nil => rfl
  | cons head tail ih =>
    change d*((head.map a).map f).sum+reserve f (d-1) (rankData a tail) =
      d*((head.map b).map f).sum+reserve f (d-1) (rankData b tail)
    simp only [List.map_map,Function.comp_def,eq,ih]

theorem single_change {ι K} [DecidableEq ι] (f : K → ℕ) (a b : ι → K) (r : ι)
    (xs : List ι) (hr : r ∈ xs) (nd : xs.Nodup) (eq : ∀ j, j ≠ r → a j = b j) :
    ((xs.map a).map f).sum + f (b r) = ((xs.map b).map f).sum + f (a r) := by
  have prior := (List.perm_cons_erase hr).map (fun j => f (b j))
  have after := (List.perm_cons_erase hr).map (fun j => f (a j))
  have rem : (xs.erase r).map (fun j => f (a j)) = (xs.erase r).map (fun j => f (b j)) :=
    List.map_congr_left (fun i hi => congrArg f (eq i (fun e => nd.not_mem_erase (e ▸ hi))))
  simp only [List.map_map,Function.comp_def,List.map_cons] at *
  rw [after.sum_eq,prior.sum_eq,rem]; simp [Nat.add_comm,Nat.add_left_comm]

theorem deletion_credit {K H D t h} {A : Instance H D} (P : Primary K) (s : Layer K A t h)
    (ok : s.OK P) (mon : Monotone D) (r : Route h) (p : Point) (member : p ∈ P.lines (s.blocks.get r))
    (param d B : ℕ) (cap : s.ranks.flatten.length ≤ B) :
    let out := s.eraseAt P r p
    out.ret.OK P ∧ out.ret.live P = (s.live P).erase p ∧
      out.time+out.ret.credit P param d B ≤ s.credit P param d B +
        2*P.factor*logBudget (P.weight (s.blocks.get r))+13*storeCharge A (2*B)+14*h+8+A.factor*(D (2*B)+1) := by
  let out := s.eraseAt P r p
  let v := out.ret
  let prior := rankData s.blocks.get s.ranks
  let after := rankData v.blocks.get s.ranks
  let U := scanUnit A B h
  let W := joinUnit P param+issue P A h B
  let S (k : K) := (unseen (P.lines k) t).card
  have hr : r ∈ s.ranks.flatten := by
    by_contra! hn; have := ok.unused r hn; rw [this,P.empty_set] at member; simp at member
  obtain ⟨valid,live,weight,cost⟩ := eraseAt_correct P s ok mon r p member B cap
  refine ⟨valid,live,?_⟩
  have keep (i : Route h) (ne : i ≠ r) : v.blocks.get i = s.blocks.get i := (s.blocks.get_put ..).trans (ite_eq_right ne)
  have mass_eq (f : K → ℕ) : mass f after + f (s.blocks.get r) = mass f prior + f (v.blocks.get r) := by
    simpa only [mass,flatten_rank,prior,after] using single_change f v.blocks.get s.blocks.get r s.ranks.flatten hr
      (List.nodup_append.mp ok.distinct).1 keep
  have reserve_eq : reserve P.weight d after = reserve P.weight d prior :=
    rank_reserve_congr P.weight _ _ weight _ _
  have primary := mass_eq P.bank
  have scan := congrArg (U*·) (mass_eq S)
  simp only [Nat.mul_add] at scan
  change out.time+(P.bank (v.blocks.get r)+storeCredit A (2*B) v.secondary.metadata v.secondary.heap.data+
    U*S (v.blocks.get r)) ≤ _ at cost
  change out.time+(mass P.bank after+W*reserve P.weight d after+U*mass S after+
    storeCredit A (2*B) v.secondary.metadata v.secondary.heap.data) ≤
    (mass P.bank prior+W*reserve P.weight d prior+U*mass S prior+
    storeCredit A (2*B) s.secondary.metadata s.secondary.heap.data)+
    2*P.factor*logBudget (P.weight (s.blocks.get r))+13*storeCharge A (2*B)+14*h+8+A.factor*(D (2*B)+1)
  change _ ≤ (P.bank (s.blocks.get r)+storeCredit A (2*B) s.secondary.metadata s.secondary.heap.data+U*S (s.blocks.get r))+
    2*P.factor*logBudget (P.weight (s.blocks.get r))+13*storeCharge A (2*B)+14*h+8+A.factor*(D (2*B)+1) at cost
  rw [reserve_eq]; omega

end DCH.Kinetic
