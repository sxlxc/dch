module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseLabels
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ArchiveDossier
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FourArchive
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseFocus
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


open TwoPhaseEngine Refine Overlay Historical
variable {J : Inputs} {line : Line} {end_ : BoundRec} {point : Point} {E : Finset Point}


def ClearOf (line : Line) (c : Cut) :=
  line.route ≠ some c.addr ∧
  (∀ v ∈ line.hitA, v ≠ c.left ∧ v ≠ c.right) ∧
  (∀ v ∈ line.hitB, v ≠ c.left ∧ v ≠ c.right)

def SafeLines (x : Data) (gone : List Cut) :=
  ∀ b, ∀ z ∈ x.archive b, ∀ e ∈ [z.lo,z.hi], ∀ l ∈ e.line, ∀ c ∈ gone, ClearOf l c

def Unused (x : Data) (d : Bool) (gone : List Cut) :=
  ∀ z ∈ x.archive (!d), ∀ e ∈ [z.lo,z.hi], ∀ c ∈ gone,
    ¬ e.hits (fun a b => a = c.left ∧ b = c.right)

theorem bare_clear (a : line.hitA = none) (b : line.hitB = none)
    (off : line.route = none) : ClearOf line c := by simp [ClearOf,a,b,off]

theorem away_cache (a : Chord.State x root h) (mc : c ∈ x.cuts d) (mv : v ∈ x.lane b) :
    v ≠ c.left ∧ v ≠ c.right := by
  have off := (off_addr (b:=d) a mv).2.1
  exact ⟨fun eq => off (.tail _ (List.mem_flatMap.mpr ⟨_,mc,by simp [eq,Cut.ids]⟩)),
    fun eq => off (.tail _ (List.mem_flatMap.mpr ⟨_,mc,by simp [eq,Cut.ids]⟩))⟩

theorem cut_disjoint (a : Chord.State x root h) (mc : c ∈ x.cuts d) (mu : u ∈ x.cuts b)
    (ne : ¬ (b = d ∧ u = c)) : List.Disjoint c.ids u.ids := by
  by_cases eq : d = b
  · subst b
    have nd := (List.nodup_cons.mp (distinct_list a d)).2
    have pw : (x.cuts d).Pairwise (fun a b : Cut => a ≠ b → List.Disjoint a.ids b.ids) :=
      (List.nodup_flatMap.mp nd).2.imp (fun {a b} sep (_ : a ≠ b) => sep)
    let sym : Std.Symm (fun a b : Cut => a ≠ b → List.Disjoint a.ids b.ids) :=
      ⟨fun _ _ sep unequal => (sep unequal.symm).symm⟩
    exact pw.forall_of_forall (fun _ _ neq => (neq rfl).elim) mc mu (fun e => ne ⟨rfl,e.symm⟩)
  exact List.disjoint_left.mpr fun i hi h' =>
    pool_disjoint a eq mu h' (.tail _ (List.mem_flatMap.mpr ⟨_,mc,hi⟩))

theorem farther (sep : List.Disjoint c.ids u.ids) (hit : v.cache ∈ u.ids) :
    v ≠ c.left ∧ v ≠ c.right := by
  exact ⟨fun eq => List.disjoint_left.mp sep (by simp [eq,Cut.ids]) hit,
    fun eq => List.disjoint_left.mp sep (by simp [eq,Cut.ids]) hit⟩

theorem clear_end (a : Chord.State x root h) (mc : c ∈ x.cuts d)
    (src : EndAt x b end_) (ml : line ∈ end_.line)
    (unused : b = !d → ¬ end_.hits (fun a b => a = c.left ∧ b = c.right)) :
    ClearOf line c := by
  rcases src with ⟨_,_,bare⟩|⟨kind,_,ray⟩
  · obtain ⟨_,_,l,r,t⟩ := bare _ ml
    exact bare_clear l r t
  obtain ⟨v,ha,hit⟩ := ray _ ml
  generalize hb : line.hitB = e at hit
  generalize rt : line.route = p at hit
  cases hit with
  | edge adj =>
    obtain ⟨one,two⟩ := DisjointCoreCreate.Bridge.Consecutive.mem adj
    simpa [ClearOf,ha,hb,rt] using And.intro (away_cache a mc one) (away_cache a mc two)
  | wall ext =>
    have mv := ext.elim List.mem_of_mem_head? List.mem_of_mem_getLast?
    simpa [ClearOf,ha,hb,rt] using away_cache a mc mv
  | @cut z mz =>
    have sep : List.Disjoint c.ids z.ids := by
      apply cut_disjoint a mc mz
      rintro ⟨eq,rfl⟩
      exact unused (by cases d <;> cases b <;> first | contradiction | rfl)
        ⟨kind,line,ml,_,ha,_,hb,rfl,rfl⟩
    have ne : z.addr ≠ c.addr :=
      fun eq => List.disjoint_left.mp sep List.mem_cons_self (eq ▸ List.mem_cons_self)
    simpa [ClearOf,ha,hb,rt,ne] using
      And.intro (farther (v:=z.left) sep (by simp [Cut.ids])) (farther (v:=z.right) sep (by simp [Cut.ids]))

theorem Unused.safe (a : Chord.State x root h) (sub : gone ⊆ x.cuts d) (unused : Unused x d gone)
    (ord : ArchiveNames.Ordinary x) (cross : ArchiveNames.Crossings x) : SafeLines x gone := by
  intro b z mz e me l ml c mc
  by_cases eq : z.owner = none
  · have src := ord b z mz eq
    have end_ : EndAt x b e := by
      rcases List.mem_cons.mp me with rfl|m
      · exact src.lo
      rw [List.mem_singleton.mp m]
      exact src.hi
    exact clear_end a (sub mc) end_ ml (fun h => unused z (h ▸ mz) _ me _ mc)
  obtain ⟨kind,clean⟩ := (cross b z mz eq).2 e me
  obtain ⟨l,r,t⟩ := clean.bare kind _ ml
  exact bare_clear l r t

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
