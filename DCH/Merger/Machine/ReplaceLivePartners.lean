module

public import DCH.Merger.Machine.ReplaceSearchFrame

/-! Every consumed finite ticket still carries the partner written for
it after all later tickets, the rays, the gap, and the three releases. -/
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

theorem transfer_linked {h k : Storage} {loc S T rev j z} (pair : NativePartners.Linked h loc S T rev j z)
    (fields : ∀f : Fin 9,f=2 ∨ f=3 → read k j f=read h j f) : NativePartners.Linked k loc S T rev j z := by
  obtain ⟨a,b,adj,mix,span,left,right⟩ := pair
  exact ⟨a,b,adj,mix,span,(fields _ (.inl rfl)).trans left,(fields _ (.inr rfl)).trans right⟩

theorem history_partners {W : Context} {K h k qs jobs} (hist : History W K h k qs jobs)
    (ok : K.Legal) (gp : GeneralPosition K.points) (ex : exclusive K)
    (current : ∀q∈qs,q.tagged∈K.eventSet) (once : (FiniteQueue.ids qs).Nodup)
    (private_ : ∀q∈qs,∀x g,W.room x g≠q.id) :
    ∀q∈qs,NativePartners.Linked k W.loc K.left.toFinset K.right.toFinset false q.id q.tagged := by
  induction hist with
  | nil => simp
  | @cons h k t q job qs os active write search rest ih =>
    have live (a) (ma : a∈qs) := current a (.tail _ ma)
    have apart (a) (ma : a∈qs) := private_ a (.tail _ ma)
    obtain ⟨free,nd⟩ := List.nodup_cons.mp (show (q.id::FiniteQueue.ids qs).Nodup from once)
    intro a ma
    rcases List.mem_cons.mp ma with rfl|ma
    · apply transfer_linked write.linked
      intro f hf
      apply (rest.frame ok gp ex live).2
      intro b mb
      exact ⟨.inl (fun eq => free (eq ▸ List.mem_map_of_mem (f:=Ticket.id) mb)),
        .inr (fun x _ g => Ne.symm (private_ _ List.mem_cons_self x g)),
        .inl (by rcases hf with rfl|rfl <;> decide)⟩
    · exact ih live nd apart a ma

variable {s u y : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old now : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room} {qs : List Ticket}
  {arg : ent.DispatchInput s dir addr old lost born} {run : arg.Result u qs now}
local notation "ctx_" => ent.scheduledContext old lost
local notation "drop_" => discarded post prior (Context.retiredIds ctx_)
local notation "active" => activeRows root l r (post.chain false) (post.chain true) post.loc

theorem BridgeEntry.DispatchInput.Result.Drained.partners (done_ : run.Drained y)
    (ok : (J).Legal) (gp : GeneralPosition (J).points) (dis : exclusive (J))
    (layout : RetirementLayout post prior room) (q) (m : q∈qs) :
    NativePartners.Linked y.heap post.loc (J).left.toFinset (J).right.toFinset false q.id q.tagged := by
  obtain ⟨h₁,h₂,h₃,_,_,_,fin,ray,last,final⟩ := done_.history
  have pairs := history_partners fin ok gp dis (fun a ma => requested_current (run.queue.issued a ma))
    run.queue.ids (fun a ma => (run.queue.valid a ma).private_)
  have other (x g) : q.id≠room x g := Ne.symm ((run.queue.valid q m).private_ x g)
  apply transfer_linked (pairs q m)
  intro f hf
  have nf : f≠5 := by rcases hf with rfl|rfl <;> decide
  have one := (ray_frame ray ok gp dis).2 q.id f (fun i _ e me =>
    ⟨.inl (Ne.symm (run.between.event q m i e me)),.inr (fun x _ => other x),.inl nf⟩)
  have two := (gap_frame last).2 q.id f (fun e _ => ⟨.inl ⟨other e.1 true,other e.2 false⟩,.inr nf⟩)
  exact Eq.trans (b:=read h₃ q.id f) (by simp [final,FingerTree.Code.read,eraseAll_lookup,run.ticket_kept layout m]) (two.trans one)

theorem BridgeEntry.DispatchInput.Result.Drained.columns (done_ : run.Drained y)
    (ok : (J).Legal) (gp : GeneralPosition (J).points) (dis : exclusive (J))
    (layout : RetirementLayout post prior room) (q) (m : q∈qs) : Column y.heap (q.id,q.x) := by
  have ticket := run.queue.valid q m
  obtain ⟨b,pos,num,den⟩ := ticket.column
  have keep := run.ticket_kept layout m
  exact ⟨b,pos,(done_.read_same ok gp dis q.id keep 0 (.inr (by decide))
    (.inl (fun x _ g => Ne.symm (ticket.private_ x g))) (.inr (by decide))).trans num,
    (done_.read_same ok gp dis q.id keep 7 (.inr (by decide)) (.inr (by decide)) (.inr (by decide))).trans den⟩

end DCH.Merger.Physical.PaperReplace
