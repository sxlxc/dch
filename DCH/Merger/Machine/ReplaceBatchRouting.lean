module

public import DCH.Merger.Machine.BridgeBatchCoverage
public import DCH.Merger.Machine.ReplaceGapRouting

/-! The whole finite/ray/gap bridge batch supplies the incoming links for
the ordered public return. The inputs from certificate publication are its
finite request coverage and the frame of the old or newly born handles. -/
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

theorem BridgeEntry.batch_routing (ent : BridgeEntry post prior v room)
    {regs : Fin 10→Word} (old : Ready ⟨regs,was⟩ I dir l r A B es) (legal : LegalReplace I d p L)
    (gone : p∉(J).points) (oldGP : GeneralPosition I.points) (gp : GeneralPosition (J).points) (ex : exclusive I) (dis : exclusive J)
    (prev : Incoming was I (locate es)) (hidden : HiddenClear was I (locate es)) {W : Context}
    (loc : W.loc=post.loc) (lo : W.lo.map Cell.point=post.guards.left.getLast?) (hi : W.hi.map Cell.point=post.guards.right.head?)
    {start h₁ h₂ h₃ : Storage} {qs fs rs now job}
    (fin : History W (J) start h₁ qs fs) (rays : Results W I (J) p now h₁ h₂ allRays rs)
    (gap : GapResult W I (J) post.guards.right h₂ h₃ job) (current : Correct (J) now)
    (allowed : ∀q∈qs,q.tagged∈requests I (J) p) (complete : ∀z∈requests I (J) p,z.tag=.finite → ∃q∈qs,q.tagged=z)
    (beforeWalk : ∀q∈(J).points,post.loc q∈start.keys ∧
      read start (post.loc q) 5=read (resetGuard v.heap post.loc post.guards.right) (post.loc q) 5)
    (reclaimed : u.heap=eraseAll h₃ (bankIds post.bank)) :
    Incoming u.heap (J) post.loc ∧ HiddenClear u.heap (J) post.loc := by
  let edges := landings (fs++rs++[job])
  have writes : PublicWrites start h₃ post.loc edges := loc ▸ actual_public_writes fin rays gap
  have expected := edits_public_fields (resetGuard v.heap post.loc post.guards.right) post.loc edges
  have scheduled := batch_coverage old.legal legal gone post.guards.publicCut oldGP gp ex dis lo hi fin rays gap current allowed complete
  apply ent.route_writes old legal gone dis prev hidden edges _ scheduled
  intro q mq
  have m := post.coord_of_point mq
  have ap := (active_cases (dir:=dir) (l:=l) (r:=r)).mpr (.inr (.inr (.inr (List.mem_map_of_mem (f:=post.loc) m))))
  obtain ⟨base,same,scene⟩ := post.staged
  have active := SourceFrame.staged scene (same ▸ SourceFrame.of_rows ent.active)
  have live := Retained.read_live (active.refs q m).2.2.1
  have reset : post.loc q∈(resetGuard v.heap post.loc post.guards.right).keys := by
    unfold resetGuard
    rw [Edit.keys]
    exact live
  have actual := writes.2 _ (beforeWalk q mq).1
  have ref_ := expected.2 _ reset
  rw [(beforeWalk q mq).2] at actual
  rw [reclaimed];simp only [FingerTree.Code.read,eraseAll_lookup,post.bank_away old _ ap,ite_false]
  exact actual.trans ref_.symm

end DCH.Merger.Physical.PaperReplace
