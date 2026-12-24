module
public import DCH.Unified.Merger.SpineCore.OwnerGeometry
public import DCH.Unified.Merger.DisjointCoreWindow.LiveWrite
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Cross
open Overlay Historical Seeding Axis DisjointCoreFront
open Set
variable {S T : Finset Point} {G K : Finset Shortcut} {τ : Params} {A I : Inputs}
  {x : Data} {g base h f : Heap} {r : ℕ} {tab : IncidentTable}
  {d : Bool} {c : Columns} {z : SiteData} {o : OwnerRec}

def Owned (x : Data) (i : ℕ) := ∃ o ∈ owners x, o.addr = i
def field (high : Bool) : Fin 10 := if high then 6 else 7
def paint (tab : IncidentTable) (high : Bool) (h : Heap) (z : SiteData) :=
  updField h (target tab high z) (field high) (.ptr z.addr)
def put (tab : IncidentTable) (h : Heap) (z : SiteData) :=
  paint tab false (paint tab true h z) z
def sweep (tab : IncidentTable) (h : Heap) (zs : List SiteData) := zs.foldl (put tab) h

variable {i : ℕ} {high : Bool} {k : Heap}

theorem owned (live : LiveGraph x r base g tab) (mz : z ∈ spine x)
    (hit : target tab high z = some i) : Owned x i := by
  unfold target at hit
  obtain ⟨v,src,val⟩ := Option.bind_eq_some_iff.mp hit
  have mem : i ∈ (slot high (tab v)).toFinset := by simp [val]
  rw [slots live high _ (source_mem live mz src)] at mem
  obtain ⟨u,m,e⟩ := Finset.mem_image.mp mem
  exact ⟨_,List.mem_toFinset.mp (Finset.mem_filter.mp m).1,e⟩

theorem viewOwner (a : ViewGraph x r base g tab) {z : SiteData} {o : OwnerRec}
    (m : z ∈ x.both) (own : z.owner = some o) :
    (∃ p q, g.lookup z.addr = some (siteRow z p q)) ∧
    g.lookup o.addr = some (ownerRow o z.addr) ∧ ∀ d, o.src d ∈ x.all := by
  obtain ⟨⟨p,q,site⟩,rd,src⟩ := owner_access a.graph m own
  exact ⟨⟨p,q,ViewPlacement.internal a.graph a.placed
    (.inr (List.mem_flatMap.mpr ⟨z,m,by simp [SiteData.ids]⟩)) site⟩,
    ViewPlacement.internal a.graph a.placed
      (.inr (List.mem_flatMap.mpr ⟨z,m,by simp [SiteData.ids,own]⟩)) rd,src⟩

theorem permit (live : ViewGraph x r base g tab) (m : Owned x i) (high : Bool) :
    Allowed g (schedule x) i (field high) := by
  obtain ⟨o,m,rfl⟩ := m
  obtain ⟨s,n,own⟩ := List.mem_filterMap.mp m
  obtain ⟨_,lk,_⟩ := viewOwner live n own
  obtain ⟨d,mem⟩ : ∃ d, s ∈ x.archive d :=
    (List.mem_append.mp n).elim (fun n => ⟨false,n⟩) (fun n => ⟨true,n⟩)
  have patch : (⟨o.addr,6,7⟩ : Patch) ∈ (jobs x d .site).map Phase.site.patch :=
    List.mem_map.mpr ⟨siteEntry s,List.mem_map_of_mem mem,by simp [siteEntry,own,Phase.patch]⟩
  refine ⟨by cases high <;> decide,⟨_,lk,by cases high <;> rfl⟩,
    ⟨o.addr,6,7⟩,?_,rfl,by cases high <;> simp [field]⟩
  cases d <;> simp only [schedule,List.mem_append] <;> tauto

theorem allowedView (live : ViewGraph x r base g tab) (mz : z ∈ spine x) (high : Bool) :
    Valid g (target tab high z) :=
  fun _ e => (permit live (owned live.origin.choose_spec.1 mz e) high).mem

theorem allowed (live : LiveGraph x r base g tab) (mz : z ∈ spine x) (high : Bool) :
    Valid g (target tab high z) :=
  allowedView live.view mz high

theorem update (live : LiveGraph x r base g tab) (mask : Mask g h (schedule x))
    (sp : Split k h f) (mz : z ∈ spine x) (high : Bool) :
    Mask g (paint tab high h z) (schedule x) ∧
    Split (paint tab high k z) (paint tab high h z) f ∧
    ∀ i, ¬ Owned x i → (paint tab high h z).lookup i = h.lookup i := by
  obtain ⟨_,lk,_⟩ := Pin.site live mask mz
  have valid : Valid g (some z.addr) := by
    rintro _ e
    obtain rfl := Option.some.inj e
    rw [←mask.keys];exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
  exact ⟨install mask (fun i e => permit live.view (owned live mz e) high) valid,
    separate sp mask (allowed live mz high) _ _,
    fun _ n => updField_lookup_ne _ _ (fun e => n (owned live mz e))⟩

theorem outside (graph : Graph x r base) (m : Owned x i) :
    i ≠ r ∧ i ∉ x.all.map Loc.cache ∧ i ∉ Ends.cuts x ∧ i ∉ (spine x).map SiteData.addr := by
  obtain ⟨o,mo,rfl⟩ := m
  obtain ⟨s,ms,own⟩ := List.mem_filterMap.mp mo
  have n : o.addr ∈ x.both.flatMap SiteData.ids :=
    List.mem_flatMap.mpr ⟨s,ms,by simp [SiteData.ids,own]⟩
  have root := (List.nodup_cons.mp graph.unique).1
  refine ⟨fun e => root (e ▸ List.mem_append_right _ n),?_,(Ends.reserved graph).2 _ n,?_⟩
  · intro hit
    obtain ⟨v,mv,e⟩ := List.mem_map.mp hit
    exact (Pin.away graph mv).2.2 (e.symm ▸ n)
  intro hit
  obtain ⟨v,mv,e⟩ := List.mem_map.mp hit
  have rd := (owner_access graph ms own).2.1
  have mb := (spine_scan x).sub mv
  obtain ⟨b,m⟩ : ∃ b, v ∈ x.archive b :=
    (List.mem_append.mp mb).elim (fun n => ⟨false,n⟩) (fun n => ⟨true,n⟩)
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp m
  have lk := ((graph.resident b).rows j hj).1
  rw [e,rd] at lk
  have bad := congrFun (Option.some.inj lk) 6
  change Word.nil = .scalar _ at bad
  contradiction

end Cross

end DCH.Unified.Merger.SpineCore.Init
