module

public import DCH.Hull.ChartSlotSoloTopRecords
import Mathlib.Tactic

/-! The three allocations are fresh and disjoint, extend the prior heap and prepend two ordered chains without touching any old records. -/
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

namespace Upper
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (Links nextAt)
variable {s t u : Machine} {node : ℕ} {d : JoinDelete.Physical.Directory} {v w stop tail : Word}
  {X Y Z : List Cell} {ps : List Point}
open Merger.Physical (head)
open Merger.Physical.SourceSplice (HasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
variable {dir l r : ℕ} {pre post xs : List Cell}

open FingerTree.Code (insertKeys)
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice
variable {zs : List Promotion}

theorem added (H : Rows 9) (x : Cell) (node dir : ℕ) (w v : Word) :
    Added H (add H x node dir w v) node dir (promoted H x dir v) w v := by
  let J := insertPair H x.base dir v
  let K := add H x node dir w v
  let a := newest H
  let b := address H
  let c := newest J
  have fa : a∉H.keys := fresh H
  have fb : b∉H.keys := by
    intro h
    apply fresh (H.insert (newest H) JoinDelete.Physical.JoinLevel.blank)
    rw [insertKeys];exact Finset.mem_insert_of_mem h
  have keys : J.keys=insert a (insert b (insert a H.keys)) := by
    unfold J insertPair
    rw [insertKeys,insertKeys,insertKeys]
  have fc : c∉J.keys := fresh J
  rw [keys] at fc
  simp only [Finset.mem_insert,not_or] at fc
  have ba : b≠a := distinct H
  have lc : K.lookup c=some (SingletonEdit.row x.base node b x.addr w) := Finmap.lookup_insert ..
  have la : K.lookup a=some (shellRow x.base b v) :=
    (Finmap.lookup_insert_of_ne _ (Ne.symm fc.1)).trans (Finmap.lookup_insert ..)
  have lb : K.lookup b=some (locRow x.base b a dir) :=
    (Finmap.lookup_insert_of_ne _ (Ne.symm fc.2.1)).trans
      ((Finmap.lookup_insert_of_ne _ ba).trans (Finmap.lookup_insert ..))
  refine ⟨?_,⟨fc.2.2.2,fa,fb⟩,⟨fc.1,fc.2.1,ba.symm⟩,
    ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩,⟨_,lc,rfl,rfl⟩,⟨_,la,rfl,rfl⟩⟩
  · intro i r rd
    have live := Finmap.mem_of_lookup_eq_some rd
    have ac : i≠c := fun e => fc.2.2.2 (e ▸ live)
    have ab : i≠b := fun e => fb (e ▸ live)
    have aa : i≠a := fun e => fa (e ▸ live)
    exact (Finmap.lookup_insert_of_ne _ ac).trans ((Finmap.lookup_insert_of_ne _ aa).trans
      ((Finmap.lookup_insert_of_ne _ ab).trans ((Finmap.lookup_insert_of_ne _ aa).trans rd)))
  all_goals
    apply Option.map_eq_some_iff.mpr
    first | exact ⟨_,la,rfl⟩ | exact ⟨_,lb,rfl⟩ | exact ⟨_,lc,rfl⟩

theorem Prepared.indices (ok : Prepared H K node dir zs) :
    ∀i∈zs.map Promotion.slot++zs.map Promotion.shell++zs.map Promotion.loc,i∈K.keys := by
  intro i hi
  simp only [List.mem_append] at hi
  rcases hi with (slot|shell)|loc
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp slot
    exact read_live (ok.issued _ hz).parent
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp shell
    exact read_live (ok.issued _ hz).tag
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp loc
  exact read_live (ok.issued _ hz).entry.name

theorem Prepared.prepend {z : Promotion} (ok : Prepared H J node dir zs)
    (step : Added J K node dir z (head (above zs)) (head (aside zs)))
    (base : Merger.Physical.Base J z.child) : Prepared H K node dir (z::zs) := by
  have sub {i} (a : i∈H.keys) : i∈J.keys := JoinDelete.Physical.JoinFork.extends_mem ok.more a
  obtain ⟨slot,shell,loc⟩ := step.new_
  have all_ : Merger.Physical.Base K z.child := by
    obtain ⟨r,hit,x,y⟩ := base
    exact ⟨_,step.more _ _ hit,x,y⟩
  obtain ⟨r,lr,xr,yr⟩ := step.shell
  obtain ⟨u,lu,xu,yu⟩ := step.top
  refine ⟨fun _ _ rd => step.more _ _ (ok.more _ _ rd),
    ⟨_,lr,xr,yr,all_,step.more.chain ok.left⟩,⟨_,lu,xu,yu,all_,step.more.chain ok.upper⟩,?_,?_,?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl|hit
    · exact step.live
    exact (ok.issued _ hit).more step.more
  · intro v hv
    rcases List.mem_cons.mp hv with rfl|hit
    · exact ⟨fun h => slot (sub h),fun h => shell (sub h),fun h => loc (sub h)⟩
    exact ok.fresh _ hit
  have excl (i) (off : i∉J.keys) :
      i∉zs.map Promotion.slot ∧ i∉zs.map Promotion.shell ∧ i∉zs.map Promotion.loc := by
    have no := fun h => off (ok.indices i h)
    simpa [not_or] using no
  obtain ⟨a,b,c⟩ := step.distinct
  have both := ok.apart
  simp only [List.map_cons,List.disjoint_append_right,List.disjoint_cons_left,
    List.disjoint_cons_right,List.mem_cons,not_or] at both ⊢
  obtain ⟨_,h1,h2⟩ := excl _ slot
  obtain ⟨h3,_,h4⟩ := excl _ shell
  obtain ⟨h5,h6,_⟩ := excl _ loc
  tauto

end Upper

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
