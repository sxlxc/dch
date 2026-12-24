module

public import DCH.Parametric.CatalogRemove

/-! Count all new chunk records, including short chunks in the transient
blocks of a cascading insertion. Each join consumes at least one old
block. Each full chunk can be paid from the mass promoted at that rank. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open IntervalTree Kinetic BlockState Tournament ChainTree Cslib.Algorithms.Lean
open scoped Classical

def issued (changes : List Promotion) := (changes.map (fun x => x.issued.born.length)).sum

theorem chain_fit {σ rep} (x : Block (σ := σ) rep) : (envelopeStream x).ret.length ≤ x.weight := by
  rw [(envelope_ok x).1]
  have nd := (upperChain_increasing x.lines).imp (fun lt e => lt.ne (congrArg Prod.fst e))
  rw [←List.toFinset_card_of_nodup nd]
  exact (Finset.card_le_card (fun _ m => upperVertices_subset _ (mem_upperChain.mp (List.mem_toFinset.mp m)))).trans x.fit

theorem publish_issues {σ ops rep φ C dep} (hs : Merger.Spec (σ := σ) ops rep φ C) (h g level : ℕ)
    (pos : 0<h) (arity : 2≤g) (c : Cache Tree dep) (k : Cache (Block rep) dep)
    (base : ℕ) (seed : Tree) (x : Block rep) (bs : Buckets (Route dep)) :
    let P := primary hs
    let data := rankData k.get bs
    let js := (journal hs g level x data).steps
    let z := publish h c base seed bs js
    let bins := (carry P g x data).buckets
    issued z.changes*h + x.weight + h*bins.flatten.length ≤
      pushMass g P.weight (fun xs => (group P xs).ret) x data + h*(data.flatten.length+1) := by
  let P := primary hs
  induction bs generalizing x level base seed with
  | nil => simp [rankData,carry,pushMass,publish,issued,primary]
  | cons q qs ih =>
    by_cases stop : q.length+1<g
    · simp only [journal,rankData,carry,pushMass,publish,issued,stop,List.map_cons,List.length_map,List.length_cons,ite_true,List.flatten_cons,List.length_append,List.map_nil,List.sum_nil,Nat.zero_mul,Nat.zero_add,Nat.add_zero]; change x.weight+_ ≤ x.weight+_; apply Nat.add_le_add_left; apply Nat.mul_le_mul_left; omega
    · let next := (group P (x::q.map k.get)).ret
      let chain := envelopeStream next
      let made := build base h chain.ret
      let data := rankData k.get qs
      let tail := publish h c made.ret.next made.ret.tree qs (journal hs g (level+1) next data).steps
      let bins := (carry P g next data).buckets
      let m := pushMass g P.weight (fun xs => (group P xs).ret) next data
      have count := (build_ok base h next.lines pos chain.ret (envelope_ok next).1).2.2.2.2.1
      have fit := chain_fit next
      have prior := ih (level+1) made.ret.next made.ret.tree next
      change issued tail.changes*h+next.weight+h*bins.flatten.length ≤ m+h*(data.flatten.length+1) at prior
      have slots : 1 ≤ q.length := by omega
      have released : h ≤ h*q.length := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left h slots
      simp only [rankData,journal,carry,pushMass,List.map_cons,List.length_cons,List.length_map,stop,ite_false,publish,List.flatten_cons,List.nil_append]
      change (made.ret.born.length+issued tail.changes)*h+x.weight+h*bins.flatten.length ≤
        x.weight+m+h*((q.map k.get++data.flatten).length+1)
      simp only [List.length_append,List.length_map,Nat.add_mul,Nat.mul_add] at *
      change made.ret.born.length*h ≤ chain.ret.length+h at count
      change chain.ret.length ≤ next.weight at fit
      omega

theorem singleton_issues (base h : ℕ) (p : Point) (pos : 0<h) : (build base h [p]).ret.born.length≤1 := by
  obtain ⟨_,valid⟩ := packList_spec h pos [p]
  obtain ⟨data,_⟩ := pieces_spec base (packList h [p]) (fun b m => List.ne_nil_of_length_pos (valid b m).1)
  change (pieces base (packList h [p])).length ≤ _
  rw [←List.length_map (f := Piece.points),data]
  exact packs_count h pos [p]

end DCH.Parametric.Outer.Catalog
