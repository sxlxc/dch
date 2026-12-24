module

public import DCH.Hull.ChartSlotSoloTopLinks
import Mathlib.Tactic

/-! The ordered upper result has exact point addresses and a live path through both counted levels for every survivor and every newly visible point. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
open PointerMachine HeapFrame JoinDelete
open Merger.Physical (Cell)
open Merger.Physical.SharedHandle.Alignment (Item locate locate_mem addresses)
open Merger.Physical.SharedHandle.Creation (headers cells)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read)
open scoped Classical

variable {H K J : Rows 9} {i j n : ℕ} {x y : Cell} {e : Item} {p : Point}
variable {q : Model}

namespace Join
open Wire (Mounted)
variable {d : JoinDelete.Physical.Directory} {S T : Finset Point} {A B : List Cell}
  {l r child leaf root : ℕ} {side : Bool} {a : Descent.Machine}
  {fork : Mounted H K d S T A B l r child leaf root}
  (issued : Wire.Issued fork x p side J a)
  (outside : p∉(if side then S else T))
variable {G M : Rows 9} {t u : Descent.Machine} {pre post xs : List Cell}
  {res : Replaced fork x p side outside J a G t}
open Merger.Physical.SharedHandle.Retained (read_live)
variable {b : Descent.Machine} {U V W : Rows 9} {P Q L R : List Cell}
  {z : Cell} {zs : List Upper.Promotion} {ok : Resident outside res pre post xs y u M}

theorem Second.inserted (snd : Second outside ok b U V W P Q L R z zs)
    (src : Children H d S T l r A B) (pt : x.point=p)
    {h : Upper.Promotion} (hit : h∈zs) :
    Reach W d root (postTable W L R zs) (pre++xs++post) h.top := by
  have lower : h.child∈xs := snd.body.ordered ▸ List.mem_map_of_mem hit
  have mem : h.child∈pre++xs++post := List.mem_append_left _ (List.mem_append_right _ lower)
  have tag := snd.body.created (snd.former outside) hit
  have alive : h.source∈L++Upper.aside zs++R :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hit))
  have loc : locate (postTable W L R zs) h.top.point=h.loc :=
    Upper.addr_eq (x:=h.source) (snd.updated outside src pt).1 alive tag
  have distinct : h.slot≠root := fun eq => (snd.body.made.fresh _ hit).1
    (eq.symm ▸ read_live ok.above.count)
  have same (f : Fin 9) (hf : f=2 ∨ f=3 ∨ f=5) :
      FingerTree.Code.read W h.slot f=FingerTree.Code.read U h.slot f :=
    (snd.body.source.same _ _ (by omega) (by omega) (by omega) (.inr (by omega))).trans
      (snd.body.active.same _ _ (by omega) (by omega) (by omega) (.inl distinct) (.inr (by omega)))
  have issued := snd.body.made.issued _ hit
  exact ⟨ok.body.handles h.child mem,(same _ (by decide)).trans issued.parent,by
    rw [loc];exact (same _ (by decide)).trans issued.loc,
    h.child,mem,rfl,(same _ (by decide)).trans issued.down⟩

theorem Second.links (snd : Second outside ok b U V W P Q L R z zs)
    (src : Children H d S T l r A B) (pt : x.point=p) :
    ∀v∈P++Upper.above zs++Q,
      Reach W d root (postTable W L R zs) (pre++xs++post) v := by
  intro v hv
  by_cases hit : v∈Upper.above zs
  · obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hit
    exact snd.inserted outside src pt hh
  apply snd.old outside src pt
  simp only [List.mem_append] at hv ⊢;tauto

theorem Second.hull (snd : Second outside ok b U V W P Q L R z zs)
    (src : Children H d S T l r A B) (pt : x.point=p) :
    JoinDelete.Physical.JoinVisibility.HullList d W (if side then S else T)
      (P++Upper.above zs++Q) :=
  ⟨snd.body.counted.chain.cells,(snd.order outside pt).2,
    fun _ h => (snd.links outside src pt _ h).base⟩

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
