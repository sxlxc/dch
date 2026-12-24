module

public import DCH.Merger.Machine.ReplaceMarkedCall

/-! Old bridge fields that the searches may leave in place. A surviving
event outside the request queue keeps its exact geometric partner.
The certificate updates do not touch the old contact or facing word. -/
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

variable {s u y z : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old now : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room} {qs : List Ticket}
  {arg : ent.DispatchInput s dir addr old lost born} {run : arg.Result u qs now}
  {done_ : run.Drained y} {dest : Tagged→ℕ} {published : done_.Reindexed z dest}
local notation "ctx_" => ent.scheduledContext old lost
local notation "drop_" => discarded post prior (Context.retiredIds ctx_)
local notation "active" => activeRows root l r (post.chain false) (post.chain true) post.loc
variable {h : Storage}
  {returned : published.Returned h}
local notation "curr" => (fun g => post.chain g)

structure BridgeEntry.DispatchInput.PriorFields (arg : ent.DispatchInput s dir addr old lost born) : Prop where
  master : read s.heap root 0=some (.ptr dir)
  private_ : ∀x∈I.eventSet,addr x≠dir
  finite : ∀x∈I.eventSet,x.tag=.finite → Column s.heap (addr x,x.point.1) ∧
    NativePartners.Linked s.heap post.loc I.left.toFinset I.right.toFinset false (addr x) x
  slots : ∀q g,∀f : Fin 9,f.val<4 → read s.heap (room q g) f=read v.heap (room q g) f

theorem BridgeEntry.MarkedDelta.before {w : Mem} (input : ent.MarkedDelta w dir addr old lost born)
    (protected_ : ent.ProtectedEvents dir addr)
    (events : EventArchive was I root dir (fun g => cells g A B) (locate es) prior addr old (footprint root l r A B es))
    (arg : ent.DispatchInput s dir addr old lost born)
    (reads : ∀j f,j≠dir ∨ (∀i,f≠rayField i) → read s.heap j f=read w.heap j f) : arg.PriorFields := by
  have public_ : post.publicRow root := .inl (active_cases.mpr (.inl List.mem_cons_self))
  refine ⟨(reads _ _ (.inl (fun eq => protected_.directory.2.1 (eq ▸ public_)))).trans
    ((input.frame.public_ _ public_ _).trans protected_.master),fun x mx => (protected_.event _ mx).2.1,?_,
    fun q g f mf => (reads _ _ (.inl (protected_.directory.2.2.1 q g))).trans (input.frame.slots _ _ _ (.inl mf))⟩
  intro x mx tag
  obtain ⟨_,ne,_,_,keep⟩ := protected_.event x mx
  have field (f) (mf : f∈[0,2,3,7]) := (reads (addr x) f (.inl ne)).trans ((input.frame.event x mx f (.inl mf)).trans (keep f))
  obtain ⟨b,pos,num,den⟩ := events.finite.column x mx tag
  obtain ⟨a,c,edge,mix,span,left,right⟩ := events.finite.partner x mx tag
  refine ⟨⟨b,pos,(field 0 (by decide)).trans num,(field 7 (by decide)).trans den⟩,a,c,edge,mix,span,?_⟩
  rw [post.stable a (mem_upperChain.mpr edge.1),post.stable c (mem_upperChain.mpr edge.2.1)]
  exact ⟨(field 2 (by decide)).trans left,(field 3 (by decide)).trans right⟩

theorem still_linked {I : Inputs} {d p L} (ok : I.Legal) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (I.replace d p L).points)
    (ex : exclusive I) (ex' : exclusive (I.replace d p L))
    {z h loc rev j} (m : z∈(I.replace d p L).eventSet) (quiet : z∉requests I (I.replace d p L) p)
    (old : NativePartners.Linked h loc I.left.toFinset I.right.toFinset rev j z) :
    NativePartners.Linked h loc (I.replace d p L).left.toFinset (I.replace d p L).right.toFinset rev j z := by
  let K := I.replace d p L
  have mem : z∈I.eventSet \ EventIndex.removeTags I K p :=
    (EventIndex.untouched_sets I K p).symm ▸ Finset.mem_sdiff.mpr ⟨m,quiet⟩
  obtain ⟨a,b,adj,_,span,pair⟩ := old
  have now_ := RequestQueue.partner_spec legal.result gp' ex' m
  have prev := RequestQueue.partner_spec ok gp ex (Finset.mem_sdiff.mp mem).1
  have eq : (a,b)=RequestQueue.partner I z := event_edge_unique upperVertex_x_injective adj prev.1 z.tag span prev.2.1
  have keep := (EventIndex.replacement_delta ok legal gp gp' ex ex').2.2 z mem
  rw [←keep,←eq] at now_
  exact ⟨a,b,now_.1,now_.2.2,now_.2.1,pair⟩

theorem BridgeEntry.DispatchInput.Result.slot_before (run : arg.Result u qs now)
    (prior_ : arg.PriorFields) (q g) (f : Fin 9) (mf : f.val<4) : read u.heap (room q g) f=read v.heap (room q g) f := by
  obtain ⟨live,off⟩ := arg.rows.slots q g
  exact (run.frame _ live f (.inl off) (.inl (arg.archive.reservedRows _ (.slot q g)).2.2)
    (.inr (by simp;omega)) (.inr (by omega)) (.inr (by omega))).trans (prior_.slots q g f mf)

end DCH.Merger.Physical.PaperReplace
