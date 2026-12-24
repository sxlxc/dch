module

public import DCH.Hull.ChartSlotGroveIndexSoloHeaders
import Mathlib.Tactic

/-! Preserve both public node payloads while updating precisely the head, tail and count fields. -/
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
  (outside : p∉(ite (side=true) S T))
variable {G M : Rows 9} {t u : Descent.Machine} {pre post xs : List Cell}
  {res : Replaced fork x p side outside J a G t}
open Merger.Physical.SharedHandle.Retained (read_live)
variable {b : Descent.Machine} {U V W : Rows 9} {P Q L R : List Cell}
  {z : Cell} {zs : List Upper.Promotion} {ok : Resident outside res pre post xs y u M}



open JoinDelete.Physical
open Grove.Prepare.Operand.Index (Indexed)
local notation "q_" => (model res.issued outside)
local notation "lc_" => fork.fork.lowerCache
local notation "uc_" => fork.fork.upperCache
local notation "all_" => (ite (side=true) S T)
local notation "left_" => (S.erase p)
local notation "right_" => (T.erase p)
local notation "below_" => (pre++xs++post)
local notation "above_" => (P++Upper.above zs++Q)
local notation "priv_" => (L++Upper.aside zs++R)
local notation "bot_" => (ite (side=true) A [])
local notation "peer_" => (ite (side=true) [] B)

variable (snd : Second outside ok b U V W P Q L R z zs)
    (src : Children H d S T l r A B)
    (single : (if side=true then T else S)={p}) (pt : x.point=p)

theorem Second.before (_snd : Second outside ok b U V W P Q L R z zs) (index : Grove.Prepare.Operand.Index.Indexed fork) (hi : i∈[root,child,leaf]) (f : Fin 9) :
    FingerTree.Code.read G i f=FingerTree.Code.read K i f := by
  obtain ⟨_,sent⟩ := res.issued.old
  have clear : i≠(q_).clear := by
    intro eq
    exact (node_off index hi).1 (List.mem_append_left _ (List.mem_append_left _
      (eq.symm ▸ (q_).clear_mem)))
  have tag : i∉(q_).es.map Item.addr :=
    fun h => (node_off index hi).1 (List.mem_append_right _ h)
  have live : i∈J.keys := res.issued.same.symm ▸ fork.owned_live _ (fork.header hi)
  exact (res.result.heap.same _ live _ (.inl clear) (.inl tag)).trans (node_cut sent fork hi f)

include snd in
theorem Second.keptHead (index : Grove.Prepare.Operand.Index.Indexed fork) (hi : i∈[root,child,leaf]) (f : Fin 9)
    (safe : i≠child ∧ i≠root ∨ f≠1 ∧ f≠2 ∧ f≠8) :
    FingerTree.Code.read W i f=FingerTree.Code.read K i f := by
  have live := fork.owned_live _ (fork.header hi)
  have current := Second.middle outside ok live
  have fresh : i∉xs.map Cell.addr := by
    intro mem
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    exact ok.fresh _ hx (res.issued.same.symm ▸ live)
  have old := fork.fork.headerApart hi
  rw [List.map_append] at old
  have src := (node_off index hi).2
  have low : FingerTree.Code.read M i f=FingerTree.Code.read G i f := by
    by_cases eq : i=child
    · subst i
      have ne := safe.resolve_left (fun h => h.1 rfl)
      by_cases tmp : f=7
      · exact tmp.symm ▸ ok.patch.backup
      exact ok.patch.same _ _ (by tauto) (by tauto) tmp (.inr (by tauto)) (.inl fresh)
    apply ok.patch.away _ _ fresh
    rw [←ok.split_]
    exact fun h => (List.mem_cons.mp h).elim eq fun m => old (List.mem_append_left _ m)
  refine Eq.trans ?_ (low.trans (snd.before outside index hi f))
  have separate : i∉Upper.scope (uc_).l (L++z::R) := by
    rw [←snd.private_]
    intro hit
    apply src
    rcases List.mem_cons.mp hit with eq|mem
    · exact List.mem_append_left _ (List.mem_append_left _ (.tail _ (List.mem_cons.mpr (.inl eq))))
    exact List.mem_append_left _ (List.mem_append_right _
      (by rw [addresses,List.map_append];exact List.mem_append_left _ mem))
  by_cases eq : i=root
  · subst i
    have ne := safe.resolve_left (fun h => h.2 rfl)
    by_cases tmp : f=7
    · subst f
      have dis : root∉(Upper.aside zs).map Cell.addr := by
        rw [Upper.shells];intro hit
        exact snd.newTop outside (List.mem_append_left _ hit) current
      obtain ⟨r,rd⟩ := Finmap.mem_iff.mp current
      rw [snd.body.source.away _ separate dis,snd.body.active.backup]
      rw [FingerTree.Code.read,FingerTree.Code.read,rd,snd.body.made.more _ _ rd]
    exact snd.body.more current f ⟨ne.1,ne.2.2,tmp,.inl ne.2.1⟩
  apply snd.body.older current _ separate
  rw [←snd.active]
  exact fun h => (List.mem_cons.mp h).elim eq fun m => old (List.mem_append_right _ m)

include snd in
theorem Second.empty (index : Grove.Prepare.Operand.Index.Indexed fork) : JoinFork.EmptyLeaf W leaf := by
  have nodes := fork.fork.ownsNodes.1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nodes
  constructor
  apply Merger.Physical.SharedHandle.Creation.lookup_of_fields
  intro f
  exact (snd.keptHead outside index (by simp : leaf∈[root,child,leaf]) f
    (.inl ⟨Ne.symm nodes.2.1,Ne.symm nodes.1.2⟩)).trans
      (Option.map_eq_some_iff.mpr ⟨_,fork.extractor.header,rfl⟩)

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
