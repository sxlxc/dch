module

public import DCH.Merger.Machine.ReplaceScheduledLayout

/-! Free the exact two lists of retired event records after their last
possible FindBridge use. The two cursors remain live through the finite,
ray and gap searches. No scan of the event set is performed. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

def releaseRetired : Routine R F := .seq 5 (cutChain 4 42 12) (cutChain 4 46 12)

theorem release_retired (s : Mem) {fs bs : List ℕ} (fits : (fs++bs).length≤12)
    (once : (fs++bs).Nodup) (front : Links s.heap 4 fs .nil) (back : Links s.heap 4 bs .nil)
    (f : s.reg 42=nextAt fs .nil) (b : s.reg 46=nextAt bs .nil) (nil_ : s.reg 5=.nil) :
    ∃u,releaseRetired.Runs s u 171 s.size ∧ u.heap=eraseAll s.heap (fs++bs) ∧
      u.reg 42=.nil ∧ u.reg 46=.nil ∧ ∀k : Reg,k∉[32,42,46] → u.reg k=s.reg k := by
  rw [List.length_append] at fits
  obtain ⟨nf,nb,apart⟩ := List.nodup_append.mp once
  obtain ⟨a,first,left,clear,frame⟩ := Capture.cut_chain 4 42 (by decide) (by decide) 12 s fs (by omega) nf front f nil_
  have second : Links a.heap 4 bs .nil := back.copy (fun j mj => by
    have no : j∉fs := fun m => apart j m j mj rfl
    simp [FingerTree.Code.read,left,eraseAll_lookup,no])
  obtain ⟨u,last,right,done_,kept⟩ := Capture.cut_chain 4 46 (by decide) (by decide) 12 a bs (by omega) nb second
    ((frame _ (by decide) (by decide)).trans b) ((frame _ (by decide) (by decide)).trans nil_)
  have small : a.size≤s.size := by rw [Store.size,left,eraseAll_keys];exact Finset.card_le_card Finset.sdiff_subset
  refine ⟨u,(Routine.seq_runs 5 first last).mono le_rfl (max_le le_rfl small),?_,
    (kept _ (by decide) (by decide)).trans clear,done_,?_⟩
  · rw [right,left];simp [eraseAll]
  · intro k mk
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at mk
    exact (kept _ mk.2.2 mk.1).trans (frame _ mk.2.1 mk.1)

variable {s u : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room}
local notation "W" => ent.scheduledContext old lost

theorem BridgeEntry.EventRows.retired_outside (rows : ent.EventRows s dir addr born)
    (layout : RetirementLayout post prior room) (a : ent.DirectoryInput s dir addr old)
    (support : SupportSeek.FiniteInput (W) I d p L addr s lost born) (prep : Prepared (W) I (J) p u)
    {j} (m : j∈(W).retiredIds) :
    ¬post.publicRow j ∧ j∉post.retiredRows prior ∧ (∀x g,room x g≠j) ∧ j∈s.heap.keys := by
  have key := (a.retired_addresses support prep).1
  obtain ⟨z,mz,rfl⟩ := Finset.mem_image.mp (key ▸ List.mem_toFinset.mpr m)
  have mem := (Finset.mem_sdiff.mp mz).1
  have avoid : ¬post.publicRow (addr z) := fun h => (rows.reserved _ h).2.2.2 z mem rfl
  obtain ⟨live,_,off⟩ := rows.events z mem
  exact ⟨avoid,(ent.outside_retired layout avoid off).2,off,live⟩

theorem BridgeEntry.EventRows.release_after (rows : ent.EventRows s dir addr born)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (layout : RetirementLayout post prior room) (a : ent.DirectoryInput s dir addr old)
    (support : SupportSeek.FiniteInput (W) I d p L addr s lost born) (prep : Prepared (W) I (J) p u)
    (z : Mem) (ports : ∀i : Reg,i∈[5,42,46] → z.reg i=u.reg i)
    (read4 : ∀i∈(W).retiredIds,read z.heap i 4=read u.heap i 4)
    (live : ∀i∈s.heap.keys,i∉bankIds post.bank → i∉post.retiredRows prior → i∈z.heap.keys) :
    ∃y,releaseRetired.Runs z y 171 z.size ∧ y.heap=eraseAll z.heap (W).retiredIds ∧
      y.size+(I.eventSet \ (J).eventSet).card=z.size ∧ y.reg 42=.nil ∧ y.reg 46=.nil ∧
      ∀k : Reg,k∉[32,42,46] → y.reg k=z.reg k := by
  obtain ⟨keys,once⟩ := a.retired_addresses support prep
  have count : (W).retiredIds.length=(I.eventSet \ (J).eventSet).card := by
    have eq := congrArg Finset.card keys
    rw [List.toFinset_card_of_nodup once,Finset.card_image_of_injOn
      (show Set.InjOn addr ↑(I.eventSet \ (J).eventSet) from fun _ m _ n =>
        support.unique (Finset.mem_sdiff.mp m).1 (Finset.mem_sdiff.mp n).1)] at eq
    exact eq
  have sub : (W).retiredIds.toFinset⊆z.heap.keys := by
    intro i mi
    obtain ⟨pub,gone,_,alive⟩ := rows.retired_outside layout a support prep (List.mem_toFinset.mp mi)
    exact live i alive (fun hit => pub (.inr (.inr hit))) gone
  have fit := count.le.trans (legal.tagged_damage ok gp gp' ex ex').1
  have links : (W).retiredIds=(W).fs.map Prod.fst++(W).bs.map Prod.fst := List.map_append
  rw [links] at fit once read4
  obtain ⟨y,run,heap,sizeA,sizeB,frame⟩ := release_retired z fit once
    (prep.retired.forward_.copy (fun i mi => read4 i (List.mem_append_left _ mi)))
    (prep.retired.backward_.copy (fun i mi => read4 i (List.mem_append_right _ mi)))
    ((ports _ (by decide)).trans prep.words.1) ((ports _ (by decide)).trans prep.words.2.1)
    ((ports _ (by decide)).trans prep.words.2.2.2.2.1)
  rw [←links] at heap
  refine ⟨y,run,heap,?_,sizeA,sizeB,frame⟩
  rw [Store.size,heap,eraseAll_keys,←count,←List.toFinset_card_of_nodup (a.retired_addresses support prep).2]
  exact Finset.card_sdiff_add_card_eq_card sub

end DCH.Merger.Physical.PaperReplace
