module

public import DCH.Parametric.Population

/-! Each promotion consumes a prefix of the current physical partition.
Consequently the witness ledger's membership and disjointness checks
are consequences of the primary, including at intermediate promotions. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer
open Kinetic BlockState IntervalTree.Ledger Finset
open scoped Classical

inductive Evolution {σ ops rep φ C} (hs : Merger.Spec (σ := σ) ops rep φ C) :
    List (Block rep) → List (Birth rep) → List (Block rep) → Prop
  | idle (ks : List (Block rep)) : Evolution hs ks [] ks
  | join (z : Birth rep) (rest : List (Block rep)) {tail final}
      (apart : Apart (primary hs) (z.inputs++rest)) (issued : z.output.lines=z.selected.biUnion id)
      (next : Evolution hs (z.output::rest) tail final) :
      Evolution hs (z.inputs++rest) (z::tail) final

theorem journal_evolution {σ ops rep φ C} (hs : Merger.Spec (σ := σ) ops rep φ C)
    (g level : ℕ) (x : Block rep) (bs : Buckets (Block rep)) (apart : Apart (primary hs) (x::bs.flatten)) :
    Evolution hs (x::bs.flatten) (journal hs g level x bs).steps (carry (primary hs) g x bs).buckets.flatten := by
  let P := primary hs
  induction bs generalizing level x with
  | nil => simpa [journal,carry] using Evolution.idle (hs := hs) [x]
  | cons q qs ih =>
    by_cases stop : q.length+1 < g
    · simpa [journal,carry,stop] using Evolution.idle (hs := hs) (x::q++qs.flatten)
    · let src := x::q
      let next := (group P src).ret
      let birth : Birth rep := ⟨level+1,src,(streams src).ret,next,(envelopeStream next).ret⟩
      have allOK : Apart P (src++qs.flatten) := apart
      have out : next.lines=birth.selected.biUnion id :=
        (group_union P src (List.pairwise_append.mp allOK).1).trans (selected_union hs src).symm
      have recur := ih (level+1) next (union_separate P src qs.flatten allOK)
      simpa only [journal,carry,stop,ite_false,List.flatten_cons,List.nil_append,birth,src,next,P,List.cons_append] using
        Evolution.join birth qs.flatten allOK out recur

theorem laced_legal {σ ops rep φ C} {hs : Merger.Spec (σ := σ) ops rep φ C} {bs : List (Birth rep)} {cs}
    (lace : Laced bs cs) (w : Population) {ks final : List (Block rep)} (evolution : Evolution hs ks bs final)
    (geometry : SpanLegal w cs) (cover : Covers w ks) :
    w.Legal cs ∧ Covers (endPop w cs) final := by
  induction lace generalizing w ks final with
  | nil => cases evolution; exact ⟨trivial,cover⟩
  | place held spans _ ih =>
    obtain ⟨tail,done⟩ := ih (w.after (.place held spans)) evolution geometry.2 (place_cover ks cover held spans)
    exact ⟨⟨geometry.1,tail⟩,done⟩
  | join z _ ih =>
    cases evolution with
    | join _ rest sep issued recur =>
      obtain ⟨allowed,post⟩ := birth_cover hs w z rest cover sep issued geometry.1
      obtain ⟨tail,done⟩ := ih (w.after z.change) recur geometry.2 post
      exact ⟨⟨allowed,tail⟩,done⟩

theorem inserted_population {σ ops rep φ C H D j t} (hs : Merger.Spec (σ := σ) ops rep φ C) {A : Instance H D}
    (s : EpochState (Block rep) H A j t) (n : ℕ) (ok : s.OK (primary hs) n) (p : Point) (fresh : p ∉ s.layer.live (primary hs))
    (w : Population) (cover : Covers w (Head.project s).data.flatten)
    (ins : Insertion rep (epochHeight j)) (run : ((Head.project s).insert hs (degree j) p).ret=some ins)
    (cs : List Mutation) (placed : Laced ins.births cs) (geometry : SpanLegal w (.singleton p::cs)) :
    w.Legal (.singleton p::cs) ∧ Covers (endPop w (.singleton p::cs)) ins.head.data.flatten := by
  let P := primary hs
  let seed := (P.singleton p).ret
  let data := (Head.project s).data
  obtain ⟨first,withP⟩ := singleton_cover hs w p data.flatten cover fresh
  have apart : Apart P (seed::data.flatten) := by
    refine List.pairwise_cons.mpr ⟨?_,ok.1.apart⟩
    intro b hb; rw [show P.lines seed={p} from P.leaf_set p,disjoint_singleton_left]
    exact fun m => fresh ((mem_blockUnion ..).2 ⟨b,hb,m⟩)
  have eq := (physical_insert_sim hs s p n ok fresh).1
  rw [run] at eq
  obtain ⟨⟨v,i⟩,_,out⟩ := Option.map_eq_some_iff.mp eq.symm
  have births := congrArg Insertion.births out
  have evo := journal_evolution hs (degree j) 0 seed data apart
  have shape := insert_geometry hs (Head.project s) _ p ins ok.1.distinct run
  have e : Evolution hs (seed::data.flatten) ins.births ins.head.data.flatten := by
    unfold Head.data; rw [shape,←births]; exact evo
  obtain ⟨next,done⟩ := laced_legal placed (w.after (.singleton p)) e geometry.2 withP
  exact ⟨⟨first,next⟩,done⟩

end DCH.Parametric.Outer
