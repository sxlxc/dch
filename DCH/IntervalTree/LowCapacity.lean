module

public import DCH.IntervalTree.AddressSubtree
import Mathlib.Tactic

/-! Low physical node capacities on the maintained partitions. Both
endpoint leaves belong to the node, and an interval assigned below the
actual root has at least one finite endpoint. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open BTree Sentinels Finset Parametric
open scoped Classical
variable {H : Type}

def RootAddr : Addressed.Root → Option ℕ
  | .empty => none
  | .live h t => some (Addressed.id h t)

theorem finite_home {g} (s : Addressed.State) (wf : s.Valid g)
    (bounded : ∀ x ∈ s.root.forget.keys, x ∈ Set.Icc (-1) 1) (u : ℕ) (off : RootAddr s.root≠some u)
    (c : Chunk) (pos : c.range.lo<c.range.hi) (owned : s.root.Owns (encode c.range.lo) (encode c.range.hi) u) :
    ∃ x, endsAt c x := by
  by_contra! no
  have lo : c.range.lo=⊥ := by
    by_contra ne; exact no _ (Or.inl (EReal.coe_toReal (ne_top_of_lt pos) ne).symm)
  have hi : c.range.hi=⊤ := by
    by_contra ne; exact no _ (Or.inr (EReal.coe_toReal ne (ne_bot_of_gt pos)).symm)
  rw [lo,hi,encode_bot,encode_top] at owned
  cases s with | mk rt f =>
    cases rt with
    | empty => contradiction
    | live h t => exact off (congrArg some (Addressed.nonroot_sentinel t wf.1 bounded owned le_rfl).symm)

theorem low_size {g h} (s : State H) (wf : s.endpoints.Valid g)
    (within : ∀ x ∈ s.endpoints.root.forget.keys, x ∈ Set.Icc (-1) 1) (homes : s.Canonical)
    (registry : s.db.links.Valid) (point : ℕ → Point) (inj : s.Inj point) (bs : Finset (Finset Point))
    (parts : ∀ B, Maintained.Partition B h) (origin : s.Origin point bs parts)
    (disjoint : (↑bs : Set (Finset Point)).Pairwise Disjoint) (unique : PairSeparated (↑(bs.biUnion id) : Set Point))
    (z : Addressed.Site) (site : z ∈ s.endpoints.root.sites) (off : RootAddr s.endpoints.root≠some z.addr) :
    s.db.links.canonical.count z.addr ≤ 2*(2*g)^z.height*(2*h) := by
  obtain ⟨ks,cap,keys⟩ := Addressed.node_keys s.endpoints wf z site
  let rows B := (Maintained.pieces (parts B).chunks).filter (fun c => decide (s.endpoints.root.Owns (encode c.range.lo) (encode c.range.hi) z.addr))
  let cuts := ks.image decode
  have limit := Maintained.low_population bs parts cuts rows (fun _ _ => List.filter_sublist) (fun B _ c hc => by
    obtain ⟨mem,found⟩ := List.mem_filter.mp hc
    have own : s.endpoints.root.Owns (encode c.range.lo) (encode c.range.hi) z.addr := of_decide_eq_true found
    obtain ⟨x,endpoint⟩ := finite_home s.endpoints wf within z.addr off c ((Maintained.valid (parts B)).2 c mem).1 own
    have both := keys _ _ own
    have included : finite x ∈ ks := endpoint.elim (fun eq => by simpa [eq] using both.1) (fun eq => by simpa [eq] using both.2)
    exact ⟨x,by simpa [cuts] using mem_image_of_mem decode included,endpoint⟩) unique disjoint
  obtain ⟨_,r⟩ := registry.2.1
  have count := Registry.occupants_ok r z.addr
  let ids := Registry.occupants s.db.links.canonical z.addr
  have injective : (ids.image point).card=ids.card := card_image_of_injOn (fun a ha b hb eq => inj a b ((count.2 a).mp ha ▸ by simp) ((count.2 b).mp hb ▸ by simp) eq)
  have enclosed : ids.image point ⊆ bs.biUnion (fun B => (rows B).toFinset.biUnion Chunk.lines) := by
    rintro p mem; obtain ⟨i,hai,rfl⟩ := mem_image.mp mem
    have placed := (count.2 i).mp hai
    obtain ⟨B,hB,c,hc,line,interval⟩ := origin _ _ placed
    have geo := (homes i _ placed).2; rw [interval] at geo
    exact mem_biUnion.mpr ⟨_,hB,mem_biUnion.mpr ⟨c,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hc,decide_eq_true geo⟩),line⟩⟩
  have incl (cs : List Chunk) : (cs.toFinset.biUnion Chunk.lines).card ≤ (cs.map (fun c => c.lines.card)).sum := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.toFinset_cons,Finset.biUnion_insert,List.map_cons,List.sum_cons]
      exact (card_union_le ..).trans (Nat.add_le_add_left ih _)
  have total := (card_le_card enclosed).trans (card_biUnion_le.trans (sum_le_sum (fun B _ => incl (rows B))))
  rw [injective,show ids.card=_ from count.1] at total
  exact (total.trans limit).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (card_image_le.trans cap)))

end DCH.IntervalTree.Maintenance
