module
public import DCH.Unified.Merger.DisjointCoreCreate.Assemble
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Split volume Name)
open Filter

/-- State at the boundary between the merge scan and directional construction. -/
structure Merged (d : Directory) (I : Inputs) (f : Heap) (s : Store R_core 10)
    (x : Data) (u : Name) (h : Heap) : Prop where
  part : Split s.heap h f
  body : Assembled x h
  heads : Heads (small s) x
  bases : Bases d I x h
  legal : I.Legal
  bare : Bare x
  sources : ∀ b, (x.lane b).map Loc.point = source I ∅ b
  names : ∀ p ∈ I.visible, ∃ v ∈ x.lane (Tie.leader I ∅ p),
    v.point = real ∅ (Tie.leader I ∅ p) p ∧ v.addr = u p
  publicOrder : PublicOrder x.hull I u
  symbolic : x.hull.map Loc.point = hull I
  geometry : ∀ᶠ t in levels, let J := painted t I ∅
    TieBookWrapper.Padded I J ∧ TiledSeed J (404*(9+I.left.length+I.right.length)) ∧
    (∀ b, (x.lane b).map (Loc.eval t) = J.side b) ∧ x.hull.map (Loc.eval t) = J.visible ∧
    (initialBridges J.left J.right).1 ≠ []

def buildMergedRoutine : Routine R_core 10 :=
  let j := Fin.castAdd spare (8 : Fin 35)
  .seq j buildSourcesRoutine (.seq j buildHullRoutine ((arrange.toRoutine 8).bank spare))

def mergeCost := 779 + scanRate*8

private theorem budget (a b c : ℕ) :
    87*(a+b)+737+1+(c*(a+4+(b+4))+22+1+17) ≤ (779+c*8)*(1+a+b) := by
  rw [Nat.add_mul (779 : ℕ),Nat.mul_assoc]
  have := Nat.mul_le_mul_left c (show a+4+(b+4) ≤ 8*(1+a+b) by omega)
  omega

theorem buildMerged_runs (d : Directory) (I : Inputs) (s : Store R_core 10) (f : Heap)
    (a b : List ℕ) (legal : I.Legal) (heap : s.heap = f) (ds : DirStored10 d f I.points)
    (left : Packet10 d f (s.reg ⟨0,by have := hregs;omega⟩) I.left a)
    (right : Packet10 d f (s.reg ⟨1,by have := hregs;omega⟩) I.right b) :
    ∃ t x u h, buildMergedRoutine.Runs s t (mergeCost*volume I)
      (f.keys.card+3*(I.left.length+I.right.length)+26) ∧ Merged d I f t x u h := by
  obtain ⟨q,one,src⟩ := buildSources_runs d I s f a b legal heap ds left right
  obtain ⟨xs,ys,p⟩ := pair src
  obtain ⟨_,l,r⟩ := p.lanes
  have L := l.points.trans (initial_sources I).1
  have R' := r.points.trans (initial_sources I).2
  obtain ⟨v,out,two,hp,top,keep,scan_⟩ :=
    buildHull_runs legal L R' l.stream r.stream p.unique l.head r.head
  obtain ⟨t,three,ht,heads⟩ := arrange_runs p top keep
  obtain ⟨z,part,body,base⟩ := assemble p scan_ ds
  rw [← hp,← ht] at part
  have sz := one.output_size
  have sz' := two.output_size
  refine ⟨t,scanned xs ys out,name I xs ys,z,
    (Routine.seq_runs _ one (Routine.seq_runs _ two three)).mono ?_ (by omega),
    part,body,heads,base,legal,bare p scan_,?_,public_names p,public_order legal p scan_,
    scan_.symbolic,?_⟩
  · rw [l.length,r.length];exact budget I.left.length I.right.length scanRate
  · intro b;cases b
    · exact l.points
    exact r.points
  filter_upwards [src.geometry,eval_unique legal L R',scan_.visible] with t g eval vis
  refine ⟨g.1,g.2.1,?_,vis,g.2.2.2⟩
  intro b;cases b
  · exact eval.2.1
  exact eval.2.2

end DCH.Unified.Merger.DisjointCoreCreate
