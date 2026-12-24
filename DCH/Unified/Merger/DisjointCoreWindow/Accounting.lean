module
public import DCH.Unified.Merger.DisjointCoreWindow.ExitAlignment
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

open ArchivePath

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc}

theorem extracted_length (graph : Graph x r h) (s : Store R_win 10) :
    (extracted s x.both).length ≤ 32 := by
  let ids := (extracted s x.both).map SiteData.addr
  have nd := ArchivePath.unique graph
  rw [both_eq] at nd
  have sub : ids.Sublist (x.both.map SiteData.addr) :=
    (List.filter_sublist).map _
  have simple : (ids.map Word.ptr).Nodup :=
    (sub.nodup nd).map (fun _ _ eq => Word.ptr.inj eq)
  have small : (ids.map Word.ptr).toFinset ⊆ (sitePorts.map (windowBank s).reg).toFinset := by
    intro w m
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
    obtain ⟨z,k,rfl⟩ := List.mem_map.mp mi
    exact List.mem_toFinset.mpr ((port_selection _).mpr (of_decide_eq_true (List.mem_filter.mp k).2))
  have bound := (Finset.card_le_card small).trans (List.toFinset_card_le _)
  rw [List.toFinset_card_of_nodup simple,List.length_map,List.length_map] at bound
  rw [List.length_map] at bound;exact bound

theorem SplicedWindow.accounting
    (out : SplicedWindow D r I K u cost b p xs J G flip pkt h f x a lo hi t) :
    ∃ es saved, SavedTape saved ((mainBank t).reg 19) es ∧
      (∃ rest, Split t.heap saved rest) ∧
      t.size + (damageOwners x lo a.pivot hi).card + (if flip then 0 else 4) =
        h.keys.card + f.keys.card + es.length + (if flip then 0 else 4 * xs.length) ∧
      (extracted t x.both).length ≤ 32 ∧
      archiveReserve (exterior t (x.archive false)) + archiveReserve (exterior t (x.archive true)) +
        archiveReserve ((extracted t x.both).map unowned) = x.reserve := by
  obtain ⟨s,y,old,base,k,tab,w,saved,cl,live,log,det,part,apart,made,joined,_,_,_,_,_,snap⟩ := out.state
  obtain ⟨es,tape,_⟩ := snap.listing
  obtain ⟨_,_,_,_,_,_,_,prior,_⟩ := cl.state
  obtain ⟨_,_,_,_,ready,_⟩ := prior.history
  let os := damageOwners x lo a.pivot hi
  have domain : os.image OwnerRec.addr ⊆ h.keys := by
    intro i m
    obtain ⟨o,hit,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨z,mz,own⟩ := List.mem_filterMap.mp (owners_mem hit)
    exact Finmap.mem_keys.mpr (live.placed.old (Finmap.mem_of_lookup_eq_some
      (owner_access live.graph mz own).2.1))
  have inj : (os.image OwnerRec.addr).card = os.card := Finset.card_image_of_injOn
    (fun _ m _ n => owner_injective live.graph ready.logic (owners_mem m) (owners_mem n))
  have retired : w.keys.card + os.card = h.keys.card := by
    rw [det.keys,log.keys,← inj];exact Finset.card_sdiff_add_card_eq_card domain
  have size : s.size = w.keys.card + (es.length + f.keys.card) := by
    rw [Store.size,part.size,rows_union_card apart,tape.keys,List.toFinset_card_of_nodup tape.unique,
      List.length_map]
  have key : t.heap.keys = y.heap.keys := joined.size
  have eq : t.size = y.size := congrArg Finset.card key
  obtain ⟨core,frame,_⟩ := joined.frame live log det ready.near
  refine ⟨es,saved,tape,⟨_,(frame.swap apart).1⟩,?_,extracted_length live.graph t,reserve_split ..⟩
  change t.size + os.card + _ = _
  cases flip
  · have res : Replaced D xs a (tab a.pivot) w (saved ∪ f) (mainBank s) (mainBank y) := made.result
    have sz : y.size + 4 = s.size + 4 * xs.length := res.size
    simp only [Bool.false_eq_true,ite_false];omega
  obtain ⟨_,_,_,_,same⟩ := made.result
  have sz : y.size = s.size := congrArg Finset.card same
  simp only [ite_true];omega

end DCH.Unified.Merger.DisjointCoreWindow
