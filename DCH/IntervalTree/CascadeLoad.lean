module

public import DCH.IntervalTree.SplitLocality
import Mathlib.Tactic

/-! Low-level load immediately before a physical cascading split. Finite
endpoints are charged to the original subtree's leaf keys. All-real
chunks can add a charge only when the currently splitting node is the
original root. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open BTree Parametric Finset Sentinels
open scoped Classical
variable {H : Type} {D : ℕ → ℕ}

theorem cascade_load {g h} (hp : VerticalHeap H D) (point : ℕ → Point) (s : State H)
    (tree : s.endpoints.Valid g) (bounded : ∀ y ∈ s.endpoints.root.forget.keys, y ∈ Set.Icc (-1) 1)
    (homes : s.Canonical) (valid : BucketMemory.Valid hp point s.db) (inj : s.Inj point)
    (bs : Finset (Finset Point)) (parts : ∀ B, Maintained.Partition B h) (origin : s.Origin point bs parts)
    (apart : (↑bs : Set (Finset Point)).Pairwise Disjoint) (unique : PairSeparated (↑(bs.biUnion id) : Set Point))
    (x : ℝ) (pre : List Addressed.Event) (e : Addressed.Event) (tail : List Addressed.Event)
    (seq : (Addressed.add g x s.endpoints).ret.2=pre++e::tail) :
    let t := (BucketMemory.splits hp point s.bounds s.db tail).ret
    t.links.canonical.count e.old ≤ 2*(2*g)^e.height*(2*h)+
      (if RootAddr s.endpoints.root=some e.old then bs.card*(2*(2*h)) else 0) := by
  let t := (BucketMemory.splits hp point s.bounds s.db tail).ret
  obtain ⟨ks,capacity,localKeys,rootHit⟩ := Addressed.add_located s.endpoints tree x pre e tail seq
  obtain ⟨ok,assign,_⟩ := BucketMemory.splits_ok hp point s.bounds s.db valid tail
  obtain ⟨_,book⟩ := ok.1.2.1
  have count := Registry.occupants_ok book e.old
  let pop := Registry.occupants t.links.canonical e.old
  let regular := pop.filter (fun i => s.bounds i≠(-1,1))
  have old (i) (mem : i ∈ pop) : ∃ k, s.db.links.canonical.owner i=some k ∧ Addressed.Cloud e tail k := by
    have here := (count.2 i).mp mem
    rw [assign] at here
    cases start : s.db.links.canonical.owner i with
    | none => simp [BucketMemory.finalHome,start] at here
    | some k =>
      have finish : Addressed.redirect (s.bounds i).1 (s.bounds i).2 tail k=e.old := by simpa [BucketMemory.finalHome,start] using here
      by_cases touched : k ∈ tail.map Addressed.Event.old
      · exact ⟨k,rfl,.inr touched⟩
      · rw [Addressed.redirect_other _ touched] at finish; exact ⟨k,rfl,.inl finish⟩
  have noroot (i) (mem : i ∈ pop \ regular) : RootAddr s.endpoints.root=some e.old := by
    obtain ⟨inPop,miss⟩ := mem_sdiff.mp mem
    have unbounded : s.bounds i=(-1,1) := by simpa [regular,inPop] using miss
    obtain ⟨k,held,cloud⟩ := old i inPop
    have home := (homes i k held).2; rw [unbounded] at home
    have top : RootAddr s.endpoints.root=some k := by
      have eq : s.endpoints.root.Owns (-1) 1 k := home
      have wf := tree.1
      generalize rt : s.endpoints.root=t at eq wf bounded ⊢
      cases t with
      | empty => contradiction
      | live level t => exact congrArg some (Addressed.nonroot_sentinel t wf bounded eq le_rfl).symm
    rw [rootHit k top cloud]; exact top
  have anomaly : (pop \ regular).card ≤ if RootAddr s.endpoints.root=some e.old then bs.card*(2*(2*h)) else 0 := by
    by_cases root : RootAddr s.endpoints.root=some e.old
    · rw [ite_eq_left root]; apply crossing_size s point bs parts origin inj _ 0
      intro i hi; obtain ⟨inside,outside⟩ := mem_sdiff.mp hi
      have full : s.bounds i=(-1,1) := by simpa [regular,inside] using outside
      obtain ⟨k,held,_⟩ := old i inside; rw [held,full]; norm_num
    · have empty : pop \ regular=∅ := eq_empty_iff_forall_notMem.mpr (fun i h => root (noroot i h))
      simp [root,empty]
  let cuts := ks.image decode
  let rows B := (Maintained.pieces (parts B).chunks).filter fun c => decide (∃ k ∈ cuts, endsAt c k)
  have limit := Maintained.low_population bs parts cuts rows (fun _ _ => List.filter_sublist)
    (fun _ _ _ hc => of_decide_eq_true (List.mem_filter.mp hc).2) unique apart
  have encodedKey (c : Chunk) (nz : (encode c.range.lo,encode c.range.hi)≠(-1,1)) (wide : c.range.lo<c.range.hi)
      (l : encode c.range.lo ∈ ks) (r : encode c.range.hi ∈ ks) : ∃ k ∈ cuts, endsAt c k := by
    have real (a : EReal) (neBot : a≠⊥) (neTop : a≠⊤) (key : encode a ∈ ks) :
        ∃ x : ℝ, x ∈ cuts ∧ a=x := by
      have eq := (EReal.coe_toReal neTop neBot).symm
      refine ⟨a.toReal,?_,eq⟩
      rw [eq,encode_coe] at key; simpa [cuts] using mem_image_of_mem decode key
    by_cases lo : c.range.lo=⊥
    · have hi : c.range.hi≠⊤ := fun eq => nz (by simp [eq,lo])
      obtain ⟨k,hk,edge⟩ := real _ (ne_bot_of_gt wide) hi r; exact ⟨k,hk,.inr edge⟩
    · obtain ⟨k,hk,edge⟩ := real _ lo (ne_top_of_lt wide) l; exact ⟨k,hk,.inl edge⟩
  have covered : regular.image point ⊆ bs.biUnion (fun B => (rows B).toFinset.biUnion Chunk.lines) := by
    rintro p inside; obtain ⟨i,hi,rfl⟩ := mem_image.mp inside; obtain ⟨member,nz⟩ := mem_filter.mp hi
    obtain ⟨k,held,cloud⟩ := old i member
    obtain ⟨B,hB,c,hc,line,range⟩ := origin i k held
    have both := localKeys _ _ k (homes i k held).2 cloud
    rw [range] at both nz
    have edge := encodedKey c nz ((Maintained.valid (parts B)).2 c hc).1 both.1 both.2
    exact mem_biUnion.mpr ⟨B,hB,mem_biUnion.mpr ⟨c,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hc,decide_eq_true edge⟩),line⟩⟩
  have held {i} (hi : i ∈ regular) : s.db.links.canonical.owner i≠none := by
    obtain ⟨_,some_,_⟩ := old i (mem_filter.mp hi).1; simp [some_]
  have one : (regular.image point).card=regular.card := card_image_of_injOn (fun i hi k hk eq => inj i k (held hi) (held hk) eq)
  have each (cs : List Chunk) : (cs.toFinset.biUnion Chunk.lines).card≤(cs.map (fun c => c.lines.card)).sum := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.toFinset_cons,Finset.biUnion_insert,List.map_cons,List.sum_cons]
      exact (card_union_le ..).trans (Nat.add_le_add_left ih _)
  have regularCap := (card_le_card covered).trans (card_biUnion_le.trans ((sum_le_sum (fun b _ => each (rows b))).trans limit))
  rw [one] at regularCap
  have smaller := Nat.mul_le_mul_right (2*h) (Nat.mul_le_mul_left 2 (show cuts.card≤(2*g)^e.height from card_image_le.trans capacity))
  have sum := card_sdiff_add_card_eq_card (s := regular) (t := pop) (filter_subset _ _)
  have size : pop.card=t.links.canonical.count e.old := count.1
  change t.links.canonical.count e.old ≤ _; omega

end DCH.IntervalTree.Maintenance
