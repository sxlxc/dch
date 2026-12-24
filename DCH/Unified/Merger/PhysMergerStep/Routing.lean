module
public import DCH.Unified.Merger.PhysMergerStep.Reverse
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
  {r m : ℕ} {b flip : Bool} {I J : Inputs} {K G : Finset Point} {p : Point} {xs : List Point}
  {u u' : Name} {a : Anchors} {lo hi : Loc} {gone : Finset ℕ}

theorem routed_source (out : EditWindow r I J K G b flip p xs u u' f x data a lo hi zs v q)
    {d : Bool} {z : SiteData} (hit : z ∈ side zs d) :
    ∃ old ∈ x.archive d, relevant x lo a.pivot hi old.addr ∧ z = reset (unowned old) := by
  obtain ⟨_,_,_,_,_,_,_,route,_⟩ := out.routed.result
  obtain ⟨src,mem,pol,rfl⟩ := mem_side.mp hit
  obtain ⟨old,mold,rfl⟩ := List.mem_map.mp (route.order.subset mem)
  obtain ⟨_,logic⟩ := out.edit.history.1
  obtain ⟨_,cert⟩ := logic.cert.exists
  obtain ⟨j,md⟩ : ∃ j, old ∈ x.archive j :=
    (List.mem_append.mp (List.mem_filter.mp mold).1).elim
      (fun e => ⟨false,e⟩) (fun e => ⟨true,e⟩)
  have eq : j = d := ((cert.directions j).polarity old md).symm.trans pol
  exact ⟨old,eq ▸ md,(out.routed.selection _).mp (of_decide_eq_true
    (List.mem_filter.mp mold).2),rfl⟩

theorem scanned_source (out : Scanned r I J K G b flip p xs u u' f x data a lo hi zs ys v q s t m gone)
    {z : SiteData} (hit : z ∈ ys) :
    ∃ old ∈ x.archive (!b), relevant x lo a.pivot hi old.addr ∧ z.addr = old.addr ∧
      z.inner = old.inner ∧ z.lo = old.lo ∧ z.hi = old.hi := by
  obtain ⟨y,my,_,_,_,_,ch,_⟩ := out.batch.source hit
  obtain ⟨old,mo,sel,rfl⟩ := routed_source out.edit.edit my
  exact ⟨old,mo,sel,ch.addr,ch.payload.1,ch.bounds⟩

theorem scanned_below (out : Scanned r I J K G b flip p xs u u' f x data a lo hi zs ys v q s t m gone)
    {τ : Params} {view : SpliceView} (cert : Certificate τ (painted τ I K) x)
    (g : History.GuardAt τ I J K G b x a lo hi view) :
    ∀ z ∈ ys, Below ((painted τ J G).side (!b)).toFinset
      ((painted τ I K).side b).toFinset (x.family τ b) τ z := by
  intro z hit
  obtain ⟨old,mo,_,_,eq,_⟩ := scanned_source out hit
  intro i mi
  rw [eq] at mi
  cases own : old.owner with
  | none =>
    exact ordinary_below g.pair.archive g.pair.ordinary old
      (List.mem_filter.mpr ⟨Data.mem_serial.mpr mo,by simp [own]⟩) i mi
  | some o =>
    rw [((cert.directions (!b)).crossings old mo o own).1] at mi
    contradiction

/-- Every plain two-equality site stays in the exterior. Neither the
origin index nor the edge index records equality descriptors. -/
theorem equality_exterior (out : EditWindow r I J K G b flip p xs u u' f x data a lo hi zs v q)
    {d : Bool} {z : SiteData} (hit : z ∈ History.plain x d)
    (left : z.lo.kind = .equality) (right : z.hi.kind = .equality) : z ∈ data.archive d := by
  obtain ⟨_,graph⟩ := PacketSite.edit_graph out.edit
  obtain ⟨ms,plain⟩ := List.mem_filter.mp hit
  have md := Data.mem_serial.mp ms
  have m : z ∈ x.both := by cases d <;> simp [Data.both,md]
  rw [out.routed.archives]
  refine List.mem_filter.mpr ⟨md,decide_eq_true fun sel => ?_⟩
  have origin {y : SiteData} {w : Loc} (my : y ∈ x.both)
      (yes : OriginAt y true w ∨ OriginAt y false w) (eq : z.addr = y.addr) : False := by
    obtain rfl := WindowQueue.site_inj graph m my eq
    simp [OriginAt,SiteData.endAt,left,right] at yes
  have miss {j : Bool} {edge : Loc → Loc → Prop} (yes : z.addr ∈ hitList (x.archive j) edge) :
      False := by
    obtain ⟨y,my,eq,h⟩ := mem_hitList.mp yes
    have both : y ∈ x.both := by cases j <;> simp [Data.both,my]
    obtain rfl := WindowQueue.site_inj graph m both eq
    simp [BoundRec.hits,left,right] at h
  rcases (out.routed.selection _).mp sel with ⟨y,my,k,mk,_,eq⟩|w|c|e
  · obtain rfl := WindowQueue.site_inj graph m my eq
    simp [show z.owner = some k from mk] at plain
  · rcases w with ⟨_,my,h,j⟩|⟨_,h⟩|⟨_,_,h⟩
    · exact origin my h j
    all_goals exact miss h
  · rcases c with ⟨_,my,h,j⟩|h|⟨_,_,h⟩
    · exact origin my h j
    all_goals exact miss h
  rcases e with ⟨_,my,h,j⟩|⟨_,h⟩|⟨_,_,h⟩
  · exact origin my h j
  all_goals exact miss h

end DCH.Unified.Merger.PhysMergerStep
