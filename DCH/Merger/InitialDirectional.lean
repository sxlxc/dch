module

public import DCH.Merger.InitialStreams
import Mathlib.Tactic

/-! A costed directional construction of the two source tapes, shortcut
family, selection records and all splitters between consecutive gates. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical OracleArray TreeSplitter
open scoped Classical

namespace Seeding

open Set MarkerGap
variable {A B : List Point}

structure Directional (A B : List Point) (chain : A=UpperChain A.toFinset) where
  out : Batch
  certs : List (PointCertificate A.toFinset B.toFinset out.cuts.toFinset)
  pieces : List (HeldSegment B.toFinset out.cuts.toFinset (storedRows A chain))
  last : ColumnArray (UpperChain A.toFinset)
  searches : ℕ
  energy : ℕ

namespace Directional
variable {chain : A=UpperChain A.toFinset} (b : Directional A B chain)

def work :=
  (initialReal A B).2+(applyVertexCuts b.out.cuts B).2+(groups b.out.bands b.certs).2+b.searches

structure Runs : Prop where
  start : (initialReal A B).1=some b.out
  labels : b.certs.map Selected.ofCertificate=b.out.selections
  columns : b.pieces.map Seeding.columns=b.out.bands
  traces : Load (storedRows A chain) b.certs (storedColumns A chain) b.pieces b.last b.searches b.energy

structure Correct : Prop where
  clipped : (applyVertexCuts b.out.cuts B).1=UpperChain (discretize B.toFinset b.out.cuts.toFinset)
  maximal : PointCertificate.Maximal b.certs.toFinset
  sorted : b.certs.Pairwise (fun a c => a.origin.1<c.origin.1)
  actual : b.out.bands=realBands A B
  active : ∀k∈b.out.cuts,k.effective B.toFinset ∧ k.Local (upperClosure A.toFinset) (upperClosure B.toFinset)
  disjoint : (b.out.cuts.toFinset : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure B.toFinset))
  count : b.out.cuts.length≤B.length
  cost : b.work+b.energy+seedBank b.last≤202*(1+A.length+B.length)

theorem Correct.cuts (ok : b.Correct) :
    ∀k∈b.out.cuts.toFinset,k.Local (upperClosure A.toFinset) (upperClosure B.toFinset) :=
  fun k h => (ok.active k (List.mem_toFinset.mp h)).2

private theorem size (cuts : List Shortcut) (selected : List Selected) (bands : List ColumnBand)
    (eq : cuts=(sweepShortcuts bands selected B).1) (sorted : B.Pairwise (fun a c => a.1<c.1)) :
    cuts.length ≤ B.length := by
  obtain ⟨ends,ord⟩ := scan_cut_endpoints (selectBands bands selected).1 B sorted
  change cuts=(MarkerGap.scan (selectBands bands selected).1 B).1 at eq
  rw [←eq] at ends ord
  have un : (cuts.map Shortcut.left).Nodup := List.pairwise_map.mpr (ord.imp (fun {a b} lt same =>
    a.ordered.not_ge (lt.le.trans_eq (congrArg Prod.fst same.symm))))
  have all_ : (cuts.map Shortcut.left).toFinset ⊆ B.toFinset := by
    intro p hp
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact List.mem_toFinset.mpr (ends k hk).1
  have card := (Finset.card_le_card all_).trans (List.toFinset_card_le B)
  simpa only [List.toFinset_card_of_nodup un,List.length_map] using card

theorem build (legal : (Inputs.mk A B).Legal)
    (gp : GeneralPosition (A.toFinset∪B.toFinset : Finset Point)) (dis : Disjoint A.toFinset B.toFinset) :
    ∃b : Directional A B legal.1,b.Runs ∧ b.Correct := by
  let S := A.toFinset
  let T := B.toFinset
  have ha : A=UpperChain S := legal.1
  have hb : B=UpperChain T := legal.2
  obtain ⟨out,cs,last,work_,energy,done,clip,labels,maximal,trace,budget⟩ := initial_stored legal gp dis
  obtain ⟨result,run,_,real,_,active,apart,_⟩ := initialReal_correct legal gp dis
  have eq : result=out := Option.some.inj (run.symm.trans done)
  subst result
  obtain ⟨Q,_,sel,_,sort,_⟩ := initializeSelected_full legal
  have spec : out=⟨realBands A B,Q.map Selected.ofCertificate,
      (sweepShortcuts (realBands A B) (Q.map Selected.ofCertificate) B).1⟩ := by
    simpa only [initialReal,sel,Option.some.injEq] using done.symm
  have count := size out.cuts (Q.map Selected.ofCertificate) (realBands A B)
    (congrArg Batch.cuts spec) (hb ▸ upperChain_increasing _)
  have sorted : cs.Pairwise (fun a c => a.origin.1<c.origin.1) := by
    have raw : out.selections.Pairwise (fun a c => a.origin.1<c.origin.1) := by
      rw [spec]
      exact List.pairwise_map.mpr sort
    rw [←labels] at raw
    rw [List.pairwise_map] at raw
    exact raw
  have order : out.bands.Pairwise (fun a c => a.2≤c.1) := by
    rw [real,ha,hb]
    exact realBands_order gp dis
  have localCuts (k) (m : k∈out.cuts.toFinset) := (active k (List.mem_toFinset.mp m)).2
  have ordinary (b : ColumnBand) (mem : b∈out.bands) :
      Ordinary (S:=S) (T:=T) (H:=out.cuts.toFinset) b := by
    rw [real] at mem
    obtain ⟨u,v,m,h,g,rfl⟩ := mem_realBands.mp mem
    obtain ⟨e,f,at_,width,inside⟩ := gate_ordinary gp dis (ha ▸ hb ▸ m) h g
    let gate (e : EdgeEquality S T ∅) : EdgeEquality S T out.cuts.toFinset :=
      ⟨e.point,e.l,e.r,e.edge,e.along,e.column,
        (front_unchanged localCuts e.inner).mpr (by simpa [clippedRegion,upperHull,T] using e.facing)⟩
    refine ⟨gate e,gate f,at_,width,?_⟩
    intro z vz pos
    exact (clipped_classification localCuts vz.1).2.mpr (by simpa [clippedRegion] using inside z vz pos)
  have widths (b) (mem : b∈out.bands) : b.1≤b.2 := by
    obtain ⟨_,_,rfl,lt,_⟩ := ordinary _ mem
    exact lt.le
  obtain ⟨parts,same,loaded⟩ := load maximal sorted trace (groups_eq _ _ order widths sorted) ordinary
  let built : Directional A B legal.1 := ⟨out,cs,parts,last,work_,energy⟩
  refine ⟨built,⟨done,labels,same,loaded⟩,clip,maximal,sorted,real,active,apart,count,?_⟩
  dsimp only [work,built]
  omega

end Directional

end Seeding

end DCH.Merger
