module

public import DCH.Merger.Machine.ReplaceBatchFrame
public import DCH.Merger.Machine.ReplaceGapRetire

/-! Reclaim the five detached records after the actual finite, ray and gap
repairs. The certificate phase may have allocated or retired its own records. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan
open scoped Classical

variable {was : Storage} {t v u : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {dir l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L dir l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

theorem BridgeEntry.retire_batch (ent : BridgeEntry post prior v room)
    (layout : RetirementLayout post prior room) (legal : LegalReplace I d p L)
    (gp : GeneralPosition (J).points) (dis : exclusive J) {W : Context} (rooms : W.room=room)
    {start h₁ h₂ h₃ : Storage} {qs fs rs now job}
    (fin : History W (J) start h₁ qs fs) (ray : Results W I (J) p now h₁ h₂ allRays rs)
    (last : GapResult W I (J) post.guards.right h₂ h₃ job) (tags : ∀q∈qs,q.tagged∈(J).eventSet)
    (tickets : ∀q∈qs,q.id∉post.retiredRows prior) (rays : ∀i,∀r∈now i,r.addr∉post.retiredRows prior)
    (carried : ∀i∈post.pivotRows,∀f : Fin 9,f≠5 → read start i f=read v.heap i f)
    (mate : read start (prior p true) 3=read v.heap (prior p true) 3)
    (live : prior p false∈start.keys) (reclaimed : u.heap=eraseAll h₃ (bankIds post.bank))
    (keys : u.heap.keys=start.keys \ (bankIds post.bank).toFinset)
    (pivot : u.reg 0=t.reg 0) (out : u.reg 49=t.reg 49) :
    ∃z,(Rooms.retireRooms d).Runs u z 17 u.size ∧ z.heap=eraseAll u.heap (post.retiredRows prior) ∧
      z.size+5=u.size ∧ (∀i : Reg,i∉[62,63,64] → z.reg i=u.reg i) ∧
      ∀q∈(post.chain false++post.chain true).map Cell.point,∀g,room q g∉post.retiredRows prior := by
  have pass (i) (mi : i∈post.retiredRows prior) (f) : read u.heap i f=read h₃ i f := by
    simp [reclaimed,FingerTree.Code.read,eraseAll_lookup,layout.banks i mi]
  have safe (i) (mi : i∈post.retiredRows prior) : (∀q∈qs,i≠q.id) ∧ (∀n,∀r∈now n,i≠r.addr) :=
    ⟨fun q m eq => tickets q m (eq ▸ mi),fun n r m eq => rays n r m (eq ▸ mi)⟩
  have base (i) (mi : i∈post.pivotRows) (f : Fin 9) (nf : f≠5) : read u.heap i f=read v.heap i f := by
    have owned := layout.subset i mi
    exact (pass i owned f).trans ((batch_frame fin ray last legal.result gp dis tags i f (.inl (safe i owned))
      (.inl (fun q m g => rooms ▸ layout.separate q (post.coord_of_vertex m) g i mi)) (.inr nf)).trans (carried i mi f nf))
  have rp := ent.carried p layout.pivot
  have paired := (ent.oldRooms p layout.pivot).second
  rw [rp] at paired
  have atOut : prior p true∈post.retiredRows prior := by simp [SplicePost.retiredRows]
  have mate' := (pass _ atOut 3).trans ((batch_frame fin ray last legal.result gp dis tags _ 3 (.inl (safe _ atOut))
    (.inr (by decide)) (.inr (by decide))).trans (mate.trans paired))
  have resident : prior p false∈u.heap.keys := by
    rw [keys];exact Finset.mem_sdiff.mpr ⟨live,fun h => layout.banks _ (by simp [SplicePost.retiredRows]) (List.mem_toFinset.mp h)⟩
  have shell := (base _ (by simp [SplicePost.pivotRows]) 0 (by decide)).trans ent.pivot.2.1
  have pay := base_copy ent.pivot.2.2 (fun j m => base _ (by simp [SplicePost.pivotRows]) j (by rcases m with rfl|rfl <;> decide))
  have occ := (base _ (by simp [SplicePost.pivotRows]) (SharedHandle.side d) (by cases d <;> decide)).trans ent.pivot.1
  obtain ⟨z,run,sz,er,regs⟩ := Rooms.retire_rooms d u _ _ _ _ (pivot.trans post.retiring.1) (out.trans layout.outPort) occ
    ⟨shell,pay⟩ mate' resident layout.distinct
  exact ⟨z,run,er,sz,regs,layout.safe⟩

end DCH.Merger.Physical.PaperReplace
