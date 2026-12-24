module

public import DCH.Kinetic.ThreadFocus
public import DCH.Kinetic.PrimaryIndex

/-! The searchable address index and its finite arena. Fresh private
addresses are consumed only for exposed vertices. A block can retain the
old cells until it is joined or retired. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic.Threaded

open ChainTree Merger JoinDelete Cslib.Algorithms.Lean

structure Index where
  tree : Threaded.Tree
  next : ℕ
  heap : Heap

structure Rep (s : Index) (S : Finset Point) : Prop where
  keys : (sequence s.tree).map Tag.point = (UpperChain S).reverse
  distinct : ((sequence s.tree).map Tag.name).Nodup
  bound : Bound (sequence s.tree) s.next
  path : Follows s.heap (sequence s.tree) none
  outside : ∀ n, s.next ≤ n → s.heap n = none

theorem Rep.ordered {s S} (h : Rep s S) : Order (sequence s.tree) := by
  apply (List.pairwise_map (R := fun (p q : Point) => q.1 < p.1) (f := Tag.point)).mp
  rw [h.keys,List.pairwise_reverse]
  exact upperChain_increasing S

theorem Rep.length {s S} (h : Rep s S) : (sequence s.tree).length = (UpperChain S).length := by
  simpa using congrArg List.length h.keys

def load (chain : List Point) : TimeM ℕ Index :=
  let xs := tags 0 chain.reverse
  let root := build xs
  ⟨⟨root.1,chain.length,install (fun _ => none) xs none⟩,root.2+6*chain.length+2⟩

theorem load_ok (S : Finset Point) :
    Rep (load (UpperChain S)).ret S ∧ (load (UpperChain S)).time ≤ 14*(UpperChain S).length+3 := by
  let chain := UpperChain S
  let xs := tags 0 chain.reverse
  obtain ⟨data,cost⟩ := build_ok xs
  have len : xs.length = chain.length := by simp [xs,tags_length]
  have size (a) (mem : a ∈ xs) : a.name < chain.length := by simpa using (tags_range _ _ mem).2
  constructor
  · refine ⟨?_,?_,?_,?_,?_⟩
    · change (sequence (build xs).1).map Tag.point = _; rw [data]; exact tags_points ..
    · change ((sequence (build xs).1).map Tag.name).Nodup; rw [data]; exact tags_distinct ..
    · change Bound (sequence (build xs).1) chain.length; rw [data]; exact size
    · change Follows _ (sequence (build xs).1) none; rw [data]; exact installed _ _ _ (tags_distinct ..)
    · intro n hn
      apply install_other
      rintro mem
      obtain ⟨a,hm,rfl⟩ := List.mem_map.mp mem
      exact (size a hm).not_ge hn
  · change (build xs).2+6*chain.length+2 ≤ _
    change _ ≤ 14*chain.length+3
    omega

/-- The old forward cell supplies the right endpoint. The balanced search
returns the left endpoint and the old leaf. No coordinate is converted
into a private address. -/
def splice (s : Index) (p : Point) (exposed : List Point) : TimeM ℕ Index :=
  match focus s.tree p with
  | none => ⟨s,1⟩
  | some (left,old) =>
    let r := (s.heap old.name).bind Cell.forward
    let xs := tags s.next exposed.reverse
    let z := Threaded.edit s.tree p xs
    ⟨⟨z.ret,s.next+exposed.length,spliceHeap s.heap left xs r⟩,
      z.time+5*height s.tree+6*exposed.length+8⟩

theorem splice_ok {s S} (h : Rep s S) {v : Tag} {l r : List Tag} (src : sequence s.tree = l++v::r)
    (points : List Point) (U : Finset Point)
    (result : (UpperChain U).reverse = l.map Tag.point ++ points.reverse ++ r.map Tag.point) :
    let z := splice s v.point points
    Rep z.ret U ∧ z.ret.next = s.next+points.length ∧
      z.time ≤ 40*(UpperChain S).length.log2+14*points.length+10 := by
  let xs := tags s.next points.reverse
  have sort := h.ordered
  have picked := focus_ok src sort
  have was := src ▸ h.path
  change Follows s.heap (l++v::r) none at was
  have old : s.heap v.name = some ⟨v.point,r.head?⟩ := by simpa using follows_at was
  have ids := src ▸ h.distinct
  have bd := src ▸ h.bound
  have seq := Threaded.edit_ok src sort xs
  have links := splice_links was ids bd points.reverse
  obtain ⟨names,cap⟩ := cover_splice ids bd points.reverse
  have work := edit_cost s.tree v.point xs
  have hgt := height_le s.tree
  rw [h.length] at work hgt
  have len : xs.length = points.length := by simp [xs,tags_length]
  simp only [splice,picked,old,Option.bind_some]
  refine ⟨⟨?_,?_,?_,?_,?_⟩,trivial,?_⟩
  · change (sequence (Threaded.edit s.tree v.point xs).ret).map Tag.point = _
    rw [seq,result]; simp [xs,tags_points]
  · change ((sequence (Threaded.edit s.tree v.point xs).ret).map Tag.name).Nodup
    rw [seq]; exact names
  · change Bound (sequence (Threaded.edit s.tree v.point xs).ret) _
    rw [seq]; simpa using cap
  · change Follows (spliceHeap s.heap l.getLast? xs r.head?) (sequence (Threaded.edit s.tree v.point xs).ret) none
    rw [seq]; exact links
  · intro n hn
    have nr : s.next+points.length ≤ n := hn
    have noFresh : n ∉ xs.map Tag.name := by
      rintro mem
      obtain ⟨a,hm,rfl⟩ := List.mem_map.mp mem
      have limit := (tags_range points.reverse s.next hm).2
      simp only [List.length_reverse] at limit
      omega
    have rest := install_other s.heap xs r.head? n noFresh
    have upper := h.outside n (by omega)
    change spliceHeap s.heap l.getLast? xs r.head? n = none
    cases eq : l.getLast? with
    | none => simpa [spliceHeap,eq,redirect] using rest.trans upper
    | some a =>
      have lt := bd a (List.mem_append_left _ (List.mem_of_mem_getLast? eq))
      have ne : n ≠ a.name := by omega
      simpa [spliceHeap,eq,redirect,Function.update_of_ne ne] using rest.trans upper
  · change (Threaded.edit s.tree v.point xs).time+5*height s.tree+6*points.length+8 ≤ _
    omega

theorem tag_at {s S} (h : Rep s S) {p : Point} (mem : p ∈ UpperChain S) :
    ∃ v l r, sequence s.tree = l++v::r ∧ v.point = p := by
  have contains : p ∈ (sequence s.tree).map Tag.point := by simpa [h.keys] using mem
  obtain ⟨v,vm,eq⟩ := List.mem_map.mp contains
  obtain ⟨l,r,loc⟩ := List.append_of_mem vm
  exact ⟨v,l,r,loc,eq⟩

def delete (s : Index) (p : Point) (hit : Bool) (fresh : List Point) : TimeM ℕ Index :=
  if hit then splice s p fresh else ⟨s,1⟩

theorem delete_ok {s S} (rep : Rep s S) {p : Point} (mem : p ∈ S)
    (hit : Bool) (iffHit : hit = true ↔ p ∈ UpperChain S) :
    let out := newlyVisible S (S.erase p)
    let z := delete s p hit out
    Rep z.ret (S.erase p) ∧ z.ret.next+hidden (S.erase p) ≤ s.next+hidden S ∧
      z.time+14*hidden (S.erase p) ≤ 14*hidden S+50*logBudget S.card := by
  let out := newlyVisible S (S.erase p)
  obtain ⟨lg,lg'⟩ : (UpperChain S).length.log2 ≤ (S.card+1).log2 ∧
      (S.card+1).log2 ≤ Nat.clog 2 (S.card+1) :=
    ⟨log2_mono ((chain_size S).trans (Nat.le_succ _)),by rw [Nat.log2_eq_log_two]; exact Nat.log_le_clog ..⟩
  have shrink := hidden_delete mem
  have mult := Nat.mul_le_mul_left 14 shrink
  rw [Nat.mul_add] at mult
  cases hit with
  | false =>
    have eq := chain_hidden mem (fun h => Bool.noConfusion (iffHit.mpr h))
    refine ⟨{rep with keys := by rw [eq]; exact rep.keys},?_,?_⟩
    · change s.next+_ ≤ _; omega
    · change 1+14*hidden (S.erase p) ≤ _; unfold logBudget; omega
  | true =>
    obtain ⟨v,l,r,src,key⟩ := tag_at rep (iffHit.mp rfl)
    have ch : UpperChain S = (r.map Tag.point).reverse++p::(l.map Tag.point).reverse := by
      have e := congrArg List.reverse rep.keys.symm
      simpa [src,List.reverse_append,List.append_assoc,key] using e
    have after_ := chain_splice (Finset.notMem_erase p S) (upperClosure_mono (Finset.erase_subset ..))
      (fun a ha ne => Finset.mem_erase.mpr ⟨ne,upperVertices_subset _ (mem_vertexFinset.mp ha)⟩) ch
    have data : (UpperChain (S.erase p)).reverse = l.map Tag.point++out.reverse++r.map Tag.point := by
      simpa [List.reverse_append,List.append_assoc,out,newlyVisible] using congrArg List.reverse after_
    obtain ⟨correct,capacity,paid⟩ := splice_ok rep src out (S.erase p) data
    rw [key] at correct capacity paid
    change out.length+_ ≤ _ at shrink
    exact ⟨correct,by change (splice s p out).ret.next+_ ≤ _; omega,
      by change (splice s p out).time+_ ≤ _; change 14*out.length+_ ≤ _ at mult; unfold logBudget; omega⟩

def space (s : Index) := s.next + s.tree.elim 0 (fun t => records t.tree) + 1

theorem space_le {s S} (rep : Rep s S) : space s ≤ s.next+2*S.card+1 := by
  have len := rep.length
  have cap := chain_size S
  cases e : s.tree with
  | none => simp [space,e]
  | some t =>
    rw [e] at len
    change (items t.tree).length = _ at len
    have bound := (size_bounds t.tree).2
    change s.next + s.tree.elim 0 _ + 1 ≤ _
    rw [e]
    change s.next+records t.tree+1 ≤ _
    omega

end DCH.Kinetic.Threaded
