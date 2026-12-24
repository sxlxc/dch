module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseResetColumns
import Mathlib.Tactic

/-! All post-pass pins name the correct cell and are attached to active vertices. -/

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

def Over (x : Data) (job : Job) (us : List Loc) (τ : Params) (C : SpineCore.Columns) :=
  ∀ v ∈ us, ∃ z ∈ spine x, z.addr = claim job v ∧ z.polarity ≠ job.lane ∧
    (v.eval τ).1 ∈ Set.Ico (C.lo z) (C.hi z)

theorem Covered.over (p : Covered I x job us) :
    ∀ᶠ τ in levels, Over x job us τ (Axis.columns τ (I τ) x) :=
  (eventually_all_finite us.finite_toSet).mpr p

theorem AdjacentRun.Processed.assigned
    (p : AdjacentRun.Processed x (rinse h us) root job.lane us dst g t gone)
    (st : Chord.State x root h) (old : Graph x root base) (new_ : Graph dst root f)
    (span : x.lane job.lane = pre ++ us ++ tail)
    (fixed : RepairedMarks x dst us lab) (cols : SameColumns lab C D)
    (cover : Over x job us τ C) (pins : Assigned x τ C h) :
    Assigned dst τ D (repinned job us g) := by
  intro u mu w rw'
  rw [lab.all] at mu
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mu
  have inc : us ⊆ x.lane job.lane := fun _ m => by simp [span,m]
  have exists_ : ∃ r, h.lookup v.cache = some r := by
    rcases List.mem_append.mp mv with m|m <;>
      obtain ⟨_,rd,_⟩ := (cache st m).1 <;> exact ⟨_,rd⟩
  obtain ⟨r,rd⟩ := exists_
  obtain ⟨_,read,e⟩ := p.written (job:=job) st inc mv rd
  rw [← Option.some.inj (read.symm.trans rw'),e]

  have give (z : SiteData) (mz : z ∈ spine x) (hit : (v.eval τ).1 ∈ Set.Ico (C.lo z) (C.hi z))
      (side : v.side ≠ z.polarity) :
      ∃ y ∈ spine dst, Word.ptr z.addr = Word.ptr y.addr ∧
        ((Relabel.loc lab.tags v).eval τ).1 ∈ Set.Ico (D.lo y) (D.hi y) ∧
        (Relabel.loc lab.tags v).side ≠ y.polarity := by
    obtain ⟨one,two⟩ := cols _ mz
    exact ⟨Incident.site lab.tags z,by rw [lab.spine];exact List.mem_map_of_mem mz,
      rfl,by rw [one,two]; exact hit,side⟩
  unfold Fuse.written
  split
  next yes =>
    have mem := anchors_subset yes
    obtain ⟨z,mz,addr,pol,hit⟩ := cover v mem
    rw [←addr]
    exact .inr ⟨(fixed.reset _ mem).mpr yes,give z mz hit (by
      rw [DisjointCoreFront.lane_side old (inc mem)];exact Ne.symm pol)⟩
  split
  · exact .inl rfl
  next off =>
    rcases pins _ mv _ rd with blank|⟨active,z,mz,ptr,hit,pol⟩
    · exact .inl blank
    rw [ptr]
    refine .inr ⟨?_,give z mz hit pol⟩
    rcases List.mem_append.mp mv with m|m <;>
      exact (outside_iff st span old new_ p fixed m off).mpr active

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
