module
public import DCH.Unified.Merger.SpineCore.OwnerHeap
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

variable {i : ℕ} {row : Row} {k : Heap}

theorem effect (lk : h.lookup i = some row) (tab : IncidentTable) (z : SiteData) :
    ∃ q, (put tab h z).lookup i = some q ∧
      q 6 = (if target tab true z = some i then .ptr z.addr else row 6) ∧
      q 7 = (if target tab false z = some i then .ptr z.addr else row 7) := by
  have step (high : Bool) {a : Heap} {v : Row} (rd : a.lookup i = some v) :
      (paint tab high a z).lookup i = some (if target tab high z = some i then
        Function.update v (field high) (.ptr z.addr) else v) := by
    unfold paint
    split
    · rename_i e
      rw [e];exact updField_lookup_self _ _ rd
    exact (updField_lookup_ne _ _ (by assumption)).trans rd
  have hit := step false (step true lk)
  exact ⟨_,hit,by split_ifs <;> rfl,by split_ifs <;> rfl⟩

theorem result (lk : h.lookup i = some row) (tab : IncidentTable) (zs : List SiteData) :
    ∃ q, (sweep tab h zs).lookup i = some q ∧
      q 6 = pick tab true i (row 6) zs ∧ q 7 = pick tab false i (row 7) zs := by
  induction zs generalizing h row with
  | nil => exact ⟨_,lk,rfl,rfl⟩
  | cons z zs ih =>
    obtain ⟨v,rd,l,u⟩ := effect lk tab z
    obtain ⟨q,eq,w,y⟩ := ih rd
    rw [l] at w
    rw [u] at y
    exact ⟨_,eq,w,y⟩

theorem written (live : LiveGraph x r base g tab) (m : Linked x r g h)
    (pins : Pin.Prepared x r g h k) : Written x tab (sweep tab k (spine x)) := by
  intro o mo
  obtain ⟨_,cache,cut,site⟩ := outside live.graph (show Owned x o.addr from ⟨o,mo,rfl⟩)
  obtain ⟨s,ms,own⟩ := List.mem_filterMap.mp mo
  obtain ⟨_,lk,_⟩ := liveOwner live ms own
  have rd := (pins.off _ cache).trans ((m.elsewhere _ site cut).trans lk)
  exact result rd tab (spine x)

structure Final (x : Data) (g k y : Heap) : Prop extends Mask g y (schedule x) where
  off : ∀ i, ¬ Owned x i → y.lookup i = k.lookup i

theorem overlay {u : Name} (live : LiveGraph x r base g tab) (l : Logical x I ∅ u)
    (m : Linked x r g h) (pins : Pin.Prepared x r g h k)
    (done_ : Final x g k (sweep tab k (spine x))) :
    SpineOverlay x g (sweep tab k (spine x)) ∧
      (sweep tab k (spine x)).lookup r = some (headerRow x) := by
  have keep {v : Loc} (mv : v ∈ x.all) :=
    done_.off v.cache fun a => (outside live.graph a).2.1 (List.mem_map_of_mem mv)
  obtain ⟨t,cert,sh⟩ := (l.cert.and pins.shape).exists
  have structure_ := (sh _ cert).1
  refine ⟨⟨done_.toMask,structure_.nonempty,structure_.streams,?_,?_,?_,?_⟩,
    (done_.off _ (fun a => (outside live.graph a).1 rfl)).trans pins.header⟩
  · intro pre z post eq
    have mz : z ∈ spine x := by simp [eq]
    rw [done_.off _ (fun a => (outside live.graph a).2.2.2 (List.mem_map_of_mem mz))]
    exact pins.links _ _ _ eq
  · intro d y my
    rw [done_.off _ (fun a => (outside live.graph a).2.2.1 (List.mem_map_of_mem (Cut.both my)))]
    exact pins.endpoints d y my
  · intro v mv
    rw [keep mv]
    exact pins.caches v mv
  filter_upwards [pins.shape,model l] with t st mod_ A ca
  obtain ⟨shape,pp,assigned⟩ := st A ca
  refine ⟨_,shape.order,shape.bounds,?_,owner_links live l (mod_ A ca) (written live m pins),
    assigned.move (fun _ mv => keep mv)⟩
  intro d P v mv clip pos zone
  rw [keep (inAll mv)]
  exact pp d P v mv clip pos zone

end Cross

end DCH.Unified.Merger.SpineCore.Init
