module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseResetOrdinary
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseResetAssigned
import Mathlib.Tactic

/-! Recover every required incoming pointer, including the first mark after an unaffected cut. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



open SpineCore SpineCore.Init Overlay
variable {A J : Inputs} {dst : Data} {lab : Relabeled x dst} {job : Job}
  {us : List Loc} {tab : IncidentTable} {A' B' : Heap} {zz : SiteData}
  {C D : SpineCore.Columns}

open Historical Set
theorem AdjacentRun.Processed.covers
    (p : AdjacentRun.Processed x (rinse h us) root job.lane us dst g t gone)
    (st : Chord.State x root h) (old : Graph x root base) (new_ : Graph dst root f)
    (span : x.lane job.lane = pre ++ us ++ tail)
    (fixed : RepairedMarks x dst us lab) (cols : SameColumns lab C D)
    (cert : BareCertificate τ A x) (newcert : BareCertificate τ A dst)
    (pad : TieBookWrapper.Padded J A) (shape : Axis.Shape τ A x C) (shape' : Axis.Shape τ A dst D)
    (paired : History.Paired τ A x d) (pins : Pinned τ A x h C d) :
    PinCoverage τ A dst (repinned job us g) d := by
  intro P u mu active pos zone
  rw [lab.lane] at mu
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mu
  have enabled := enabled_of_pin new_ (newcert.directions d)
    (show Relabel.loc lab.tags v ∈ dst.lane d by rw [lab.lane];exact List.mem_map_of_mem mv)
    active
  have inc : us ⊆ x.lane job.lane := fun _ m => by simp [span,m]
  by_cases held : v ∈ us
  · obtain ⟨_,read,_⟩ := (cache st mv).1
    obtain ⟨row,lk,val⟩ := p.written (job:=job) st inc (mem_all mv) read
    exact ⟨row,lk,by rw [val,Fuse.written,ite_eq_left ((fixed.reset v held).mp enabled)];simp⟩
  have had := (outside_iff st span old new_ p fixed mv held).mp enabled

  have vert : v.eval τ ∈ upperVertices (A.side d).toFinset := by
    rw [←mem_upperChain,←pad.legal.side_canonical,←(cert.directions d).source]
    exact List.mem_map_of_mem mv
  have ne (a : EdgeEquality (A.side (!d)).toFinset (A.side d).toFinset (dst.family τ d)) :
      (v.eval τ).1 ≠ a.point.1 := by
    obtain ⟨b,e⟩ := P.strip.toGeometry.cross P.strip.lo P.strip.hi a (P.range a)
    rw [←e]
    exact b.no_vertex vert
  change (v.eval τ).1 ∈ Icc P.e.point.1 P.f.point.1 at pos
  change (v.eval τ).1 ∈ forwardZone _ _ _ at zone
  obtain ⟨e,ld,z,mz,eq,lt⟩ := Axis.landing P.archive P.ordinary (shape'.bounds d)
    ⟨pos.1,pos.2.lt_of_ne (ne P.f)⟩ zone ne
  rw [←shape'.streams] at mz
  obtain ⟨m,side⟩ := List.mem_filter.mp mz
  rw [lab.spine] at m
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp m
  have live : (v.eval τ).1 ∈ Ico (C.lo w) (C.hi w) := by
    rw [←(cols _ mw).1,←(cols _ mw).2]
    exact ⟨eq.le.trans ld.le,lt⟩
  obtain ⟨_,read,occupied⟩ := old_occupied old shape cert pad.legal paired pins mv had
    mw (beq_iff_eq.mp side) live
  obtain ⟨row,lk,val⟩ := p.written (job:=job) st inc (mem_all mv) read
  have off : v ∉ anchors us := fun hit => held (anchors_subset hit)
  exact ⟨row,lk,by rw [val,Fuse.written,ite_eq_right off,ite_eq_right held];exact occupied⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
