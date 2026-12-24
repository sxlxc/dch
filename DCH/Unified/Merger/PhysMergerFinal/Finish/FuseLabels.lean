module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseActual
import Mathlib.Tactic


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



open AdjacentRun
variable {dst : Data} {us : List Loc}


/-- A relabeling that changes shortcut information only.  The shortcut
families are supplied separately by the geometric and physical proofs. -/
structure Relabeled (x y : Data) where
  tags : Relabel.Links
  incident : tags.incident = Loc.incident
  lane : ∀ d, y.lane d = (x.lane d).map (Relabel.loc tags)
  archive : ∀ d, y.archive d = (x.archive d).map (Incident.site tags)
  serial : ∀ d, y.serial d = (x.serial d).map (Incident.site tags)
  hull : y.hull = x.hull.map (Relabel.loc tags)
  jump : y.jump = x.jump

namespace Relabeled
variable {src out : Data}

def keep : Relabel.Links := ⟨Loc.incident,Loc.shortcut⟩

theorem keep_site : Incident.site keep = id := by
  have stay : Relabel.loc keep = id := rfl
  have hit : Incident.line keep = id := by
    ext q; simp [Incident.line,stay]
  have stop : Incident.bound keep = id := by
    ext q; simp [Incident.bound,hit,stay]
  have owner : Incident.owner keep = id := rfl
  ext q
  simp [Incident.site,owner,stop,stay]

def refl (x : Data) : Relabeled x x :=
  ⟨keep,rfl,fun _ => (List.map_id _).symm,fun _ => by rw [keep_site,List.map_id],
    fun _ => by rw [keep_site,List.map_id],(List.map_id _).symm,rfl⟩

theorem all (r : Relabeled x dst) : dst.all = x.all.map (Relabel.loc r.tags) := by
  rw [Data.all,Data.all,r.lane,r.lane,List.map_append]

theorem both (r : Relabeled x dst) : dst.both = x.both.map (Incident.site r.tags) := by
  rw [Data.both,Data.both,r.archive,r.archive,List.map_append]

def compose (a b : Relabel.Links) : Relabel.Links :=
  ⟨b.incident ∘ Relabel.loc a,b.shortcut ∘ Relabel.loc a⟩

theorem site (a b : Relabel.Links) :
    Incident.site b ∘ Incident.site a = Incident.site (compose a b) := by
  have hit : Incident.line b ∘ Incident.line a = Incident.line (compose a b) := by
    funext q
    simp only [Function.comp_apply,Incident.line,Option.map_map]
    rfl
  have stop : Incident.bound b ∘ Incident.bound a = Incident.bound (compose a b) := by
    funext q
    simp only [Function.comp_apply,Incident.bound,Option.map_map,hit]
    rfl
  funext q
  simp only [Function.comp_apply,Incident.site,Option.map_map,List.map_map]
  have step (z : BoundRec) : Incident.bound b (Incident.bound a z) = Incident.bound (compose a b) z :=
    congrFun stop z
  rw [step,step]
  rfl

def trans (r : Relabeled x src) (q : Relabeled src dst) : Relabeled x dst := by
  refine ⟨compose r.tags q.tags,?_,?_,?_,?_,?_,q.jump.trans r.jump⟩
  · funext v
    change q.tags.incident (Relabel.loc r.tags v) = _
    rw [q.incident]
    exact congrFun r.incident v
  · intro d;rw [q.lane,r.lane,List.map_map];rfl
  · intro d;rw [q.archive,r.archive,List.map_map,site]
  · intro d;rw [q.serial,r.serial,List.map_map,site]
  rw [q.hull,r.hull,List.map_map]
  rfl

def clear (x : Data) (d : Bool) (cs : List Cut) (vs : List Loc) :
    Relabeled x (cleared x d cs vs) :=
  ⟨wiped vs,rfl,fun _ => rfl,fun _ => rfl,cleared_serial,rfl,rfl⟩

def add (x : Data) (d : Bool) (cs : List Cut) (c : Cut) (vs : List Loc) :
    Relabeled x (result x d cs c vs) :=
  ⟨⟨Loc.incident,fun v => (paint c.addr vs v).shortcut⟩,rfl,fun _ => rfl,
    fun _ => rfl,fun b => by
      rw [Data.serial]
      exact ite_eq_left ((x.serial_perm b).map (paintSite c.addr vs)),rfl,rfl⟩

end Relabeled

theorem AdjacentRun.Processed.relabeled (p : Processed x h root d us dst g t gone) :
    Nonempty (Relabeled x dst) := by
  rcases p.trace with ⟨_,_,rfl,_⟩|⟨cs,k,m,strip,install⟩
  · exact ⟨.refl _⟩
  rcases install.born with ⟨_,rfl,_⟩|⟨l,mid,r,c,_,_,_,model,rfl,_⟩
  · exact ⟨.clear x d cs us⟩
  exact ⟨(Relabeled.clear x d cs us).trans (.add _ _ _ _ _)⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
