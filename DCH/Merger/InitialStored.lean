module

public import DCH.Merger.SeedSweep
public import DCH.Merger.StaticSelection
import Mathlib.Tactic

/-! Complete stored-site construction for all the genuine gated streaks of
one polarity at creation. The selected family survives the actual clipping,
and the initialized splitter states carry the credits used by replacement. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open Set
open scoped Classical

def storedRows {S : Finset Point} (L : List Point) (canonical : L=UpperChain S) : CandidateTable S :=
  ⟨((records none L).pmap Neighbors.siteInput (canonical ▸ upper_records S)).toArray,by
    simp only [List.map_pmap,Neighbors.siteInput,List.pmap_eq_map,records_points]
    exact canonical⟩

def storedColumns {S : Finset Point} (L : List Point) (canonical : L=UpperChain S) : ColumnArray (UpperChain S) :=
  canonical ▸ ColumnArray.build L (canonical ▸ upperChain_increasing S)

theorem storedColumns_valid {S : Finset Point} (L : List Point) (canonical : L=UpperChain S) (x : ℝ) : (storedColumns L canonical).Valid x := by
  subst L
  exact ColumnArray.valid_build (upperChain_increasing S) x

theorem storedColumns_size {S : Finset Point} (L : List Point) (canonical : L=UpperChain S) : (storedColumns L canonical).keys.size=L.length := by
  subst L
  simp [storedColumns,ColumnArray.build,SplitArraySpec.build,SplitArraySpec.size]

theorem initial_stored {A B : List Point} (legal : (Inputs.mk A B).Legal)
    (gp : GeneralPosition (A.toFinset ∪ B.toFinset : Finset Point)) (dis : Disjoint A.toFinset B.toFinset) :
    let tab := storedRows A legal.1
    let arr := storedColumns A legal.1
    ∃ (out : Batch) (Q : List (PointCertificate A.toFinset B.toFinset out.cuts.toFinset))
      (last : ColumnArray (UpperChain A.toFinset)) (work energy : ℕ),
      (initialReal A B).1=some out ∧ (applyVertexCuts out.cuts B).1=UpperChain (discretize B.toFinset out.cuts.toFinset) ∧
      Q.map Selected.ofCertificate=out.selections ∧ PointCertificate.Maximal Q.toFinset ∧
      BandSeeds tab arr (groups out.bands Q).1 last work energy ∧
      (initialReal A B).2+(applyVertexCuts out.cuts B).2+(groups out.bands Q).2+work+energy+seedBank last ≤
        200*(A.length+B.length)+2*out.cuts.length+200 := by
  let S := A.toFinset
  let T := B.toFinset
  have sa : A=UpperChain S := legal.1
  have tb : B=UpperChain T := legal.2
  obtain ⟨Q,maxim,selected,_,sort,num⟩ := initializeSelected_full legal
  let V := Q.map Selected.ofCertificate
  let Bs := realBands A B
  have order : Bs.Pairwise (fun a b => a.2≤b.1) := by change (realBands A B).Pairwise _; rw [sa,tb]; exact realBands_order gp dis
  have ordinary (b : ColumnBand) (hb : b∈Bs) : Ordinary (S:=S) (T:=T) (H:=∅) b := by
    obtain ⟨u,v,m,h,g,rfl⟩ := mem_realBands.mp hb
    exact gate_ordinary gp dis (sa ▸ tb ▸ m) h g
  let cuts := (sweepShortcuts Bs V B).1
  let out : Batch := ⟨Bs,V,cuts⟩
  have done : (initialReal A B).1=some out := by simp only [initialReal,selected]; rfl
  have keep := sweep_retained Bs Q maxim sort order ordinary
  dsimp only at keep
  change ∃ L : List (PointCertificate S T (sweepShortcuts Bs V (UpperChain T)).1.toFinset), _ at keep
  rw [←tb] at keep
  obtain ⟨cs,maximal,sorted,record⟩ := keep
  have localCuts : ∀ k∈cuts.toFinset, k.Local (upperClosure S) (upperClosure T) := by
    obtain ⟨actual,done',_,_,_,safe,_⟩ := initialReal_correct legal gp dis
    obtain rfl : actual=out := Option.some.inj (done'.symm.trans done)
    exact fun k h => (safe k (List.mem_toFinset.mp h)).2
  have lifted (b : ColumnBand) (hb : b∈Bs) : Ordinary (S:=S) (T:=T) (H:=cuts.toFinset) b := by
    obtain ⟨e,f,rfl,width,inside⟩ := ordinary b hb
    let lift (e : EdgeEquality S T ∅) : EdgeEquality S T cuts.toFinset :=
      ⟨e.point,e.l,e.r,e.edge,e.along,e.column,(front_unchanged localCuts e.inner).mpr (by simpa [clippedRegion,upperHull] using e.facing)⟩
    refine ⟨lift e,lift f,rfl,width,?_⟩
    intro v hv hx
    exact (clipped_classification localCuts hv.1).2.mpr (by simpa [clippedRegion] using inside v hv hx)
  let tab := storedRows A legal.1
  let arr := storedColumns A legal.1
  obtain ⟨last,work,energy,trace,budget⟩ := seed_all Bs cs maximal sorted order lifted tab arr (fun _ _ x _ => storedColumns_valid A legal.1 x)
  obtain ⟨actual,done',clip,clipCost⟩ := initial_real_clipped legal gp dis
  obtain rfl : actual=out := Option.some.inj (done'.symm.trans done)
  have size : arr.keys.size=A.length := storedColumns_size A legal.1
  have init : seedBank arr≤10*A.length := by unfold seedBank SplitArray.potential; rw [size]; omega
  have nb : Bs.length≤(gates A B).length := (List.length_map ..).le.trans ((List.length_filter_le ..).trans (neighbors_length _))
  have cg := gates_length A B
  have nMeet := meetings_linear A B
  have nc : cs.length=Q.length := by simpa [V] using congrArg List.length record
  refine ⟨out,cs,last,work,energy,done,clip,record,maximal,trace,?_⟩
  change _+_+(groups Bs cs).2+work+energy+seedBank last ≤ _
  omega

end DCH.Merger.Overlay
