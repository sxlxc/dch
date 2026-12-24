module
public import DCH.Unified.Merger.PhysMergerStep.Missing
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerStep
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open Overlay Historical DisjointCoreTwoPhase Filter
open DisjointCoreWindow.History (Guarded)

open Opening SideQueue CutList RetireQueue SearchBounds
variable {s t q v : Mem} {x data : Data} {f : Heap} {zs ys : List SiteData}
  {r m : ℕ} {flip : Bool} {I J : Inputs} {K G : Finset Point} {p : Point} {xs : List Point}
  {u u' : Name} {a : Anchors} {lo hi : Loc} {gone : Finset ℕ}

def MissingPayload (τ : Params) (I J : Inputs) (K G : Finset Point)
    (p : Point) (ys : List SiteData) :=
  ∃ z : Point, (∀ y ∈ ys, z ∉ y.inner.map (Loc.eval τ)) ∧
    ∀ {H L : Finset Shortcut}
      (model : ArchiveWindow (painted τ J G).left.toFinset (painted τ I K).right.toFinset
        (painted τ J G).right.toFinset H L),
      model.view.old = TieBookWrapper.winner τ I K p →
      ∀ rows, List.Forall₂ (OpenBand τ (painted τ J G).right.toFinset)
        model.part.live.bands rows → ∃ y ∈ rows, z ∈ y.inner.map (Loc.eval τ)

def StaleExterior (τ : Params) (J : Inputs) (G : Finset Point) (data : Data) (t : Mem) (pivot : Loc) :=
  ∃ z ∈ data.archive true, z.owner = none ∧ z.inner = [] ∧
    t.heap.lookup z.lo.addr = some (boundRow z.lo) ∧
    t.heap.lookup z.hi.addr = some (boundRow z.hi) ∧
    (z.lo.vertex = pivot ∨ z.hi.vertex = pivot) ∧
    ∀ (S : Finset Point) (L : Finset Shortcut)
      (i j : SiteEnd (painted τ J G).right.toFinset S L),
      ¬ (z.lo.matches τ false i ∧ z.hi.matches τ true j)

/-- Changing the historical witness, permuting the queue or rewriting
descriptor and cursor fields cannot supply the missing stationary point. -/
theorem MissingPayload.no_alignment {τ : Params}
    (missing : MissingPayload τ I J K G p ys)
    (batch : Batch t.heap (ends s) 32 (side zs false) ys m gone) :
    ¬ Nonempty (Opening.Alignment τ I J K G false p xs flip data s (side zs false)) := by
  rintro ⟨al⟩
  obtain ⟨z,off,need⟩ := missing
  obtain ⟨y,my,hit⟩ := need al.model al.old ys ((batch.aligned al.cursors al.faces).imp
    fun _ _ hit => hit.1)
  exact off y my hit

theorem first_right {tail : List Point} (out : Scanned r I J K G true flip p xs u u' f x data a lo hi zs ys v q s t m gone)
    (edit : PerturbedEdit I K true p xs J G flip) (first : I.right = p :: tail) :
    ∀ᶠ τ in levels, MissingPayload τ I J K G p ys ∧ StaleExterior τ J G data t a.pivot := by
  obtain ⟨_,logic⟩ := out.edit.edit.edit.history.1
  filter_upwards [padding_alternates edit first,out.geometry,logic.cert,edit.geometry,
    TieBookWrapper.padded logic.legal K,out.edit.edit.edit.pivot_eval edit]
    with τ alt hist cert call pad pivot
  obtain ⟨same,view,old,_,w,⟨fr⟩,_⟩ := hist
  obtain ⟨g,z,edge,gate,top,mem,arc⟩ := alt.witness
  have left : (painted τ I K).left.toFinset = (painted τ J G).left.toFinset :=
    congrArg List.toFinset same
  have result := forced (A:=painted τ I K) fr left rfl old edge gate top mem arc
  constructor
  · refine ⟨z,payload_missing (scanned_below out cert w) result.2.1,?_⟩
    intro H L model eq rows al
    have req := forced (A:=painted τ I K) model.fringe left rfl eq edge gate top mem arc
    apply payload_required al req.2.2
    rw [←left]
    have chain := BaseChain.of_canonical (call.1.legal.side_canonical false)
    exact (chain.vertices _).mp (List.mem_toFinset.mp mem)
  have visible : view.old ∈ upperVertices (((painted τ J G).side (!true)).toFinset ∪
      ((painted τ I K).side true).toFinset : Finset Point) := by
    rw [←same,old]
    exact mem_upperChain.mp call.1.edit.exposed
  obtain ⟨z,mz,owner,nil,hit,bad⟩ := stale_exterior out.edit.edit w visible result.1
  obtain ⟨_,_,_,_,sp,_,_,_,ext,_⟩ := out.frame.frame
  have live := ext true z mz
  obtain ⟨pre,post,eq⟩ := out.edit.edit.routed.near.span
  have mp : a.pivot ∈ x.all := List.mem_append_right _ (by
    rw [eq];simp)
  have sameLoc (l : Loc) (ml : l ∈ x.all) (e : l.eval τ = view.old) : l = a.pivot :=
    List.inj_on_of_nodup_map (eval_simple pad cert) ml mp (e.trans (old.trans pivot.symm))
  exact ⟨z,mz,owner,nil,sp.read live.lo.2.1,sp.read live.hi.2.1,
    hit.imp (sameLoc _ live.lo.1) (sameLoc _ live.hi.1),bad⟩

end DCH.Unified.Merger.PhysMergerStep
