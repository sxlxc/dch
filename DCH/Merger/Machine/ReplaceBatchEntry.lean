module

public import DCH.Merger.Machine.ReplaceGapEntry
public import DCH.Merger.Machine.BridgeRetirementDirectory

/-! Enter the general bridge search with the retired queues left by
the certificate difference and ray pass. Only the saved public right
guard's incoming link is cleared here. -/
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

def BridgeEntry.context (ent : BridgeEntry post prior v room) (queues : Bool→List RetiredEntry) : Context :=
  {ent.gapContext with fs := queues false, bs := queues true}

/-- Fields used by the search from the splice. Certificate records can
be allocated and released away from the rows described here. -/
structure BridgeEntry.SearchFrame (ent : BridgeEntry post prior v room) (s : Mem) : Prop where
  source : ∀g j,j∈ent.gapContext.sourceIds g → ∀f : Fin 9,f∈[0,1,2,8] → read s.heap j f=read v.heap j f
  bypass : ∀g o j,j∈groupIds (post.bank g) o → ∀f : Fin 9,f∈[0,1,2] → read s.heap j f=read v.heap j f
  payloads : ∀q∈I.visible,∀j f,PayloadField (ent.oldCell q) j f → read s.heap j f=read v.heap j f
  pair : ∀q,q∈I.visible ∨ (∃g,∃c∈post.chain g,c.point=q) →
    read s.heap (post.loc q) 7=read v.heap (post.loc q) 7 ∧
    read s.heap (room q true) 3=read v.heap (room q true) 3 ∧
    (∀g,read s.heap (room q g) 2=read v.heap (room q g) 2) ∧
    (∀g,room q g∈v.heap.keys → room q g∈s.heap.keys)
  ports : ∀j : Reg,j∈[1,3,5,16,17,19,24,25,26,27] → s.reg j=v.reg j

theorem BridgeEntry.SearchFrame.carry {ent : BridgeEntry post prior v room} {s : Mem} (frame : ent.SearchFrame s)
    (q : Point) (known : q∈I.visible ∨ ∃g,∃c∈post.chain g,c.point=q)
    (old : Room v.heap post.loc room q) : Room s.heap post.loc room q :=
  let pairs := frame.pair q known
  ⟨pairs.1.trans old.first,pairs.2.1.trans old.second,fun g => pairs.2.2.2 g (old.resident g)⟩

theorem BridgeEntry.SearchFrame.scene {ent : BridgeEntry post prior v room} {s : Mem} (frame : ent.SearchFrame s)
    (queues : Bool→List RetiredEntry) : CrossingRoute.Scene (J) s post.chain (headers l r) post.bank post.loc room := by
  have current (g) (c) (m : c∈post.chain g) := frame.carry c.point (.inr ⟨g,c,m,rfl⟩) (ent.scene.slots g c m)
  exact (ent.context queues).transfer_scene ent.scene frame.source frame.bypass
    (fun g => frame.ports _ (by cases g <;> decide)) (fun g f => frame.ports _ (by cases g <;> cases f <;> decide))
    (fun g c m => Retained.read_live (current g c m).first) current

theorem BridgeEntry.open_batch (ent : BridgeEntry post prior v room)
    (s : Mem) (queues : Bool→List RetiredEntry) (frame : ent.SearchFrame s)
    (rows : Retarget.RetiredRows I (J) s.heap post.loc (queues false) (queues true) 4)
    (links : residentLists s queues) :
    let W := ent.context queues
    let u : Mem := {s with heap:=resetGuard s.heap post.loc post.guards.right}
    ((optionalWrite 3 5 5 : Code).code 5).Runs s u 2 s.size ∧
      Prepared W I (J) p u ∧ W.lo.map Cell.point=post.guards.left.getLast? ∧ W.hi.map Cell.point=post.guards.right.head? := by
  let W := ent.context queues
  let u : Mem := {s with heap:=resetGuard s.heap post.loc post.guards.right}
  have oldPayload (q) (m : q∈I.visible) : HasPayload v.heap (ent.oldCell q) := by
    simpa [BridgeEntry.oldCell,m] using (ent.publicRows q m).choose_spec
  have pay (q) (m : q∈I.visible) := payload_fields (oldPayload q m) (frame.payloads q m)
  have scene := frame.scene queues
  have contacts : OldContacts I s.heap post.loc room p := by
    constructor;intro a b ab mix ap bp
    obtain ⟨x,y,xp,yp,ra,rb,apart,dst,src⟩ := ent.contacts.find a b ab mix ap bp
    have aa := Or.inl (b:=∃g,∃c∈post.chain g,c.point=a) (mem_upperChain.mpr ab.1)
    have bb := Or.inl (b:=∃g,∃c∈post.chain g,c.point=b) (mem_upperChain.mpr ab.2.1)
    exact ⟨x,y,xp,yp,frame.carry _ aa ra,frame.carry _ bb rb,apart,((frame.pair a aa).2.2.1 true).trans dst,((frame.pair b bb).2.2.1 false).trans src⟩
  have lp (q) (m : q∈post.guards.left) : q∈I.visible := post.guards.publicCut ▸ List.mem_append_left _ m
  have rp (q) (m : q∈post.guards.right) : q∈I.visible := post.guards.publicCut ▸ List.mem_append_right _ (.tail _ m)
  have guardPay (o : Option Point) (visible : ∀q∈o,q∈I.visible) : ∀c∈o.map ent.oldCell,HasPayload s.heap c := by
    intro c m;obtain ⟨q,hq,rfl⟩ := Option.mem_map.mp m;exact pay q (visible q hq)
  have hold (j : Reg) (m : j∈[1,3,5,19]) : s.reg j=t.reg j := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl <;> exact (frame.ports _ (by decide)).trans (ent.ports _ (by decide))
  have nil_ := (hold 5 (by decide)).trans post.ports.2.2.2.2.2.2.2.2.2.1
  have zero := (hold 19 (by decide)).trans post.ports.2.2.2.2.2.2.2.2.1
  have a : s.reg 1=name (post.guards.left.getLast?.map post.loc) := by rw [←List.getLast?_map];exact (hold _ (by decide)).trans post.ports.1
  have b : s.reg 3=name (post.guards.right.head?.map post.loc) := by rw [←List.head?_map];exact (hold _ (by decide)).trans post.ports.2.1
  have nreg (o : Option Point) : name (o.map post.loc)=word (o.map ent.oldCell) := by cases o <;> rfl
  have before : Prepared W I (J) p s := ⟨scene,contacts, fun q m => ⟨rfl,rfl,pay q m⟩,rows,
    ⟨(links false).1,(links true).1,a.trans (nreg _),b.trans (nreg _),nil_,zero⟩,
    guardPay _ (fun q m => lp q (List.mem_of_getLast? m)),guardPay _ (fun q m => rp q (List.mem_of_head? m))⟩
  have live (j) (m : j∈post.guards.right.head?.map post.loc) : j∈s.heap.keys := by
    obtain ⟨q,hq,rfl⟩ := Option.mem_map.mp m
    exact Retained.read_live (pay q (rp q (List.mem_of_head? hq))).1
  have exec : (optionalWrite 3 5 5).exec s=some u := by
    change (optionalWrite 3 5 5).exec s=some {s with heap:=(Edit.mk (post.guards.right.head?.map post.loc) 5 .nil).apply s.heap}
    simpa only [nil_] using optional_exec (v:=5) (f:=5) b nil_ live
  have keys : u.heap.keys=s.heap.keys := Edit.keys ..
  have same (j) (f : Fin 9) (safe : f≠5) : read u.heap j f=read s.heap j f := Edit.read_same _ _ _ _ (.inr safe)
  have after_ := before.keep (t:=u) keys (fun j f h => same j f (by
    rcases h with ⟨g,_,m⟩|⟨g,b,_,m⟩|⟨_,m⟩|⟨c,_,m⟩|⟨c,_,m⟩|⟨q,_,m⟩
    all_goals first | rcases m with ⟨_,rfl⟩|⟨_,rfl|rfl⟩ <;> decide | simp [W,BridgeEntry.context,BridgeEntry.gapContext] at m;omega))
    (fun _ _ => rfl) (fun _ => ⟨same _ _ (by decide),same _ _ (by decide)⟩)
    (contacts.copy (fun _ _ => same _ _ (by decide)) (fun _ _ => same _ _ (by decide))
      (fun _ _ _ => same _ _ (by decide)) (fun _ _ _ m => keys ▸ m))
  have mapped (o : Option Point) : (o.map ent.oldCell).map Cell.point=o := by cases o <;> rfl
  exact ⟨(Script.sound _ 5 exec).1,after_,mapped _,mapped _⟩

end DCH.Merger.Physical.PaperReplace
