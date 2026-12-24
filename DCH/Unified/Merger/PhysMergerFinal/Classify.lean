module
public import DCH.Unified.Merger.PhysMergerFinal.PatchTest
public import DCH.Unified.Merger.PhysMergerFinal.KindSwitch
public import DCH.Machine.Call
import Mathlib.Tactic

/-! One physical bit for all sufficiently small perturbations. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out}
  {z : SiteData} {east wall : Bool} {frame : Heap} {q : Exact.Query} {v : State}

def ProbeArgs (w : Work root I J K G u b flip p xs h f s out) (t : CursorMem)
    (z : SiteData) (v : State) :=
  v.heap = (copied t w.a.pivot).heap ∧ bankRegs v 0 = .ptr z.addr ∧
  bankRegs v 1 = .ptr w.a.pivot.cache ∧ bankRegs v 2 = .ptr (copyAddr t) ∧
  bankRegs v 12 = .ptr w.lo.cache ∧ bankRegs v 13 = .ptr w.hi.cache ∧ bankRegs v 15 = .nil ∧
  Padded v (frontSource w.post).patch.rows w.q w.o

def Work.Decides (w : Work root I J K G u b flip p xs h f s out) (z : SiteData) (east : Bool)
    (value : Word) :=
  ∀ᶠ τ in levels,
    let S := ((painted τ J G).side (!b)).toFinset
    let V := ((painted τ I K).side b).toFinset
    let T := ((painted τ J G).side b).toFinset
    let H := w.x.family τ b
    let d := if east then z.hi else z.lo
    (∃ e : SiteEnd S V H, d.matches τ east e ∧ Nonempty (Updated T (discretize T H) H e)) ∧
    ∀ e : SiteEnd S V H, d.matches τ east e →
      (value = .nil ↔ roof (UpperChain T) e.point.1 < e.point.2) ∧
      ∀ upd : Updated T (discretize T H) H e,
        upd.current.inversions = (if value = .nil then 1 else 0)

def Work.Agrees (w : Work root I J K G u b flip p xs h f s out)
    (z : SiteData) (east wall : Bool) (q : Exact.Query) :=
  ∀ᶠ τ in levels,
    let S := ((painted τ J G).side (!b)).toFinset
    let V := ((painted τ I K).side b).toFinset
    let H := w.x.family τ b
    ∀ e : SiteEnd S V H, (if east then z.hi else z.lo).matches τ east e →
      if wall then q.c.eval τ = e.point else Exact.Intersection q τ e.point

private theorem same_output {m : Machine} {a c d : State} {k j n p}
    (first : m.Runs a c k j) (second : m.Runs a d n p) : c = d := by
  obtain ⟨x,eq,one,_⟩ := first.call
  obtain ⟨y,other,two,_⟩ := second.call
  exact eq.symm.trans ((congrArg m.memory (one.unique two).1).trans other)

theorem Work.decide_runs (mem : z ∈ stream false w.hist)
    (load : Zone.Loaded v frame q w.lo w.hi)
    (split : Split v.heap w.o frame) (live : PinnedLane w.data frame b)
    (inc : CertRefine.Seed.Contains w.ext frame) (query : w.Agrees z east wall q) :
    ∃ y, (Scan.test wall).Runs v y (Scan.rate wall * (1+xs.length)) v.size ∧
      y.heap = v.heap ∧ w.Decides z east (bankRegs y 14) := by
  have all := (w.ordered.and query).and (w.test_runs wall load split live inc)
  obtain ⟨τ,⟨⟨a,_,_,_,_,_,order,_⟩,geo⟩,test⟩ := all.exists
  obtain ⟨i,j,lo,ord,hi,low,high,_⟩ := order.stationary_band mem
  let d := if east then j else i
  have matches_ : (if east then z.hi else z.lo).matches τ east d := by
    cases east
    · exact low
    exact high
  have rng : d.point.1 ∈ Set.Icc a.w.faces.p.point.1 a.w.faces.q.point.1 := by
    unfold d
    split
    · exact ⟨lo.trans ord.1.le,hi⟩
    exact ⟨lo,ord.1.le.trans hi⟩
  obtain ⟨y,go,hp,_⟩ := test a.toSlab d (geo d matches_) rng
  refine ⟨y,go,hp,?_⟩
  filter_upwards [all] with level data
  obtain ⟨⟨⟨a,_,_,_,_,_,order,_⟩,geo⟩,test⟩ := data
  obtain ⟨i,j,lo,ord,hi,low,high,_⟩ := order.stationary_band mem
  intro S V T H bound
  have domain (e : SiteEnd S V H) (ok : bound.matches level east e) :
      e.point.1 ∈ Set.Icc a.w.faces.p.point.1 a.w.faces.q.point.1 := by
    cases east
    · have same := Cursor.same_column a.fr.oldGP a.fr.oldDis a.fr.oldGP a.fr.oldDis low ok
      rw [←same];exact ⟨lo,ord.1.le.trans hi⟩
    have same := Cursor.same_column a.fr.oldGP a.fr.oldDis a.fr.oldGP a.fr.oldDis high ok
    rw [←same];exact ⟨lo.trans ord.1.le,hi⟩
  constructor
  · let e := if east then j else i
    have ok : bound.matches level east e := by cases east;exact low;exact high
    have roof := RoofSite.on_domains a.fr.gp a.fr.dis (G:=H)
      (fun k mk => (a.fr.cuts k mk).shrink Set.Subset.rfl a.fr.shrink) a.fr.domain
    obtain ⟨upd,_⟩ := Updated.fresh e (storedColumns (UpperChain (discretize T H)) rfl) roof
      (domain e ok) (storedColumns_valid _ rfl _) (clippedRegion_mono a.fr.shrink H)
    exact ⟨e,ok,⟨upd⟩⟩
  intro e ok
  obtain ⟨other,run,_,inv,bit⟩ := test a.toSlab e (geo e ok) (domain e ok)
  rw [same_output go run]
  exact ⟨inv.1,bit⟩

end DCH.Unified.Merger.PhysMergerFinal.Start
