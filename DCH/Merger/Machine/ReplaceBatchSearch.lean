module

public import DCH.Merger.Machine.ReplaceBatchRouting
public import DCH.Merger.Machine.BridgeFiniteSchedule

/-! The bridge phase of Replace runs the scheduled finite queue, the ray
slots and the gap on one heap, then releases the captured bypasses.
Its ordered-report links and amortized charge come from that execution. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {dir l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L dir l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

theorem BridgeEntry.search_batch (ent : BridgeEntry post prior v room)
    {regs : Fin 10→Word} (old : Ready ⟨regs,was⟩ I dir l r A B es) (legal : LegalReplace I d p L)
    (gone : p∉(J).points) (oldGP : GeneralPosition I.points) (gp : GeneralPosition (J).points) (ex : exclusive I) (dis : exclusive J)
    (prev : Incoming was I (locate es)) (hidden : HiddenClear was I (locate es)) {W : Context}
    (loc : W.loc=post.loc) (bank : W.bank=post.bank) (rooms : W.room=room)
    (lo : W.lo.map Cell.point=post.guards.left.getLast?) (hi : W.hi.map Cell.point=post.guards.right.head?)
    (s : Mem) (inner : Reg→Word) (outer : Fin (R+R)→Word) {qs} (scheduled : Scheduled W I (J) p s qs)
    (layout : RepairBatch.Layout W I (J) qs) (prep : Prepared W I (J) p s)
    (past now : Ray→Option RayRow) (earlier : Correct I past) (current : Correct (J) now) (directory : ℕ)
    (rayLayout : RayScan.Layout W I (J) directory now) (apart : Between W (J) directory qs now)
    (rays : PhysicalRays W directory past now s) (requests_ : ∀i,RequestData W I (J) p s.heap i past now)
    (pivot : s.reg 0=.ptr (post.loc p)) (beforeWalk : ∀q∈(J).points,post.loc q∈s.heap.keys ∧
      read s.heap (post.loc q) 5=read (resetGuard v.heap post.loc post.guards.right) (post.loc q) 5)
    (sel next : Finset Point) (keep : PreservesSelections I (J) sel next) (csp : ℕ) :
    ∃(u : Mem) (hi' : Reg→Word) (tmp : Fin (R+R)→Word) (k : ℕ) (h₁ h₂ h₃ : Storage) (fs rs : List (Option ExecutedSearch)) (gap : Option ExecutedSearch),
      (RepairBatch.replacement W.link).Runs ((s.extend inner).extend outer) ((u.extend hi').extend tmp) k s.size ∧
      Incoming u.heap (J) post.loc ∧ HiddenClear u.heap (J) post.loc ∧
      History W (J) s.heap h₁ qs fs ∧ Results W I (J) p now h₁ h₂ allRays rs ∧ GapResult W I (J) post.guards.right h₂ h₃ gap ∧
      u.heap=eraseAll h₃ (bankIds post.bank) ∧ u.heap.keys=s.heap.keys \ (bankIds post.bank).toFinset ∧
      (∀k : Reg,k∉[24,25,26,27,32,36,37] → u.reg k=s.reg k) ∧
      k+bridgePotential (J) next csp*potentialScale≤fixedCost W.link+(2*L.length+20)*perTicket W.link+
        (2*L.length+21)*searchCost 0+(bridgePotential I sel csp+L.length*(csp+4)+16)*potentialScale := by
  have inject (q) (m : q∈I.visible) (e : W.loc q=W.loc p) : q=p := by
    rw [loc,post.stable q m,post.stable p legal.exposed] at e
    exact old.indexed.uniqueHandle q (ready_visible_coord old m) p (ready_visible_coord old legal.exposed) e
  have apart' (g f i) (mi : i∈groupIds (W.bank g) f) (q) (mq : q∈upperVertices (J).points) (b : Bool) : i≠W.room q b :=
    rooms ▸ ent.bankPrivate g f i (bank ▸ mi) q (post.coord_of_vertex mq) b
  obtain ⟨u,h,b,h₁,h₂,h₃,fs,rs,gap,run,fin,ray,final,free,keys,_,regs'⟩ :=
    replacement_run old.legal legal gone post.guards.publicCut oldGP gp ex dis W lo hi qs layout scheduled.ids scheduled.issued
      past now earlier current directory rayLayout apart inject s inner outer prep scheduled.valid scheduled.links scheduled.head_
      rays (loc ▸ pivot) requests_ (bankIds post.bank) (bank ▸ .refl _) post.bypasses.2.1 post.bypasses.1 apart'
  have rep := ent.batch_routing old legal gone oldGP gp ex dis prev hidden loc lo hi fin ray final current scheduled.issued scheduled.complete beforeWalk free
  have pay := replacement_budget (v:=post.view) (d:=d) (fresh:=L) (pre:=post.guards.left) (post:=post.guards.right)
    old.legal (by simpa only [post.old] using legal) (by simpa only [post.old] using post.valid) (by simpa only [post.old] using gone)
    (by simpa only [post.old] using post.guards.publicCut) oldGP (by simpa only [post.old] using gp) ex (by simpa only [post.old] using dis)
    W lo hi post.seeds (fun g => bank ▸ post.pairs g) sel next (by simpa only [post.old] using keep) csp
    scheduled.tags (by simpa only [post.old] using scheduled.issued) (by simpa only [post.old] using current)
    (by simpa only [post.old] using fin) (by simpa only [post.old] using ray) (by simpa only [post.old] using final)
  exact ⟨u,h,b,_,h₁,h₂,h₃,fs,rs,gap,run,rep.1,rep.2,fin,ray,final,free,keys,regs',by simpa only [post.old] using pay⟩

end DCH.Merger.Physical.PaperReplace
