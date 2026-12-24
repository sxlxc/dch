module

public import DCH.Merger.Machine.ReplaceAllocatedScene
public import DCH.Merger.Machine.BridgeGapRelease

/-! Enter the gap branch from the spliced sources. An old gap precludes
finite and virtual equality events on both roofs. The saved public guards
give the actual endpoint payloads. Clear the right guard before searching,
so a former incoming bridge can disappear without leaving a stale pointer. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {dir l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L dir l r A B es xs slots} {prior room : Point→Bool→ℕ}

def openGap : Code := .seq (assign (.clear 42)) (.seq (assign (.clear 46)) (optionalWrite 3 5 5))

def BridgeEntry.oldCell (ent : BridgeEntry post prior v room) (q : Point) : Cell :=
  ⟨post.loc q,if h : q∈I.visible then (ent.publicRows q h).choose else 0,q⟩

def BridgeEntry.gapContext (ent : BridgeEntry post prior v room) : RepairBatch.Context :=
  ⟨⟨post.chain,headers l r,post.loc,post.bank,post.guards.left.getLast?.map ent.oldCell,post.guards.right.head?.map ent.oldCell⟩,
    room,ent.oldCell,[],[],4⟩

def gapState (post : SplicePost was t I d p L dir l r A B es xs slots) (v : Mem) : Mem :=
  ⟨((v.put 42 .nil).put 46 .nil).reg,resetGuard v.heap post.loc post.guards.right⟩

theorem BridgeEntry.open_gap (ent : BridgeEntry post prior v room)
    (empty : I.eventSet=∅) :
    (openGap.code 5).Runs v (gapState post v) openGap.cost v.size ∧
    Prepared ent.gapContext I (I.replace d p L) p (gapState post v) ∧
    ent.gapContext.lo.map Cell.point=post.guards.left.getLast? ∧ ent.gapContext.hi.map Cell.point=post.guards.right.head? := by
  let W := ent.gapContext
  let J := I.replace d p L
  let s := (v.put 42 .nil).put 46 .nil
  let u := gapState post v
  have keep (i : Reg) (a : i≠42) (b : i≠46) : s.reg i=v.reg i :=
    (Function.update_of_ne b ..).trans (Function.update_of_ne a ..)
  have lp : ∀q∈post.guards.left,q∈I.visible := fun q m => post.guards.publicCut ▸ List.mem_append_left _ m
  have rp : ∀q∈post.guards.right,q∈I.visible := fun q m => post.guards.publicCut ▸ List.mem_append_right _ (.tail _ m)
  have oldrow (q) (m : q∈I.visible) : HasPayload v.heap (ent.oldCell q) := by
    simpa [BridgeEntry.oldCell,m] using (ent.publicRows q m).choose_spec
  have guardPay (o : Option Point) (live : ∀q∈o,q∈I.visible) : ∀c∈o.map ent.oldCell,HasPayload v.heap c := by
    intro c m;obtain ⟨q,hq,rfl⟩ := Option.mem_map.mp m;exact oldrow q (live q hq)
  have left := guardPay _ (fun q m => lp q (List.mem_of_getLast? m))
  have right := guardPay _ (fun q m => rp q (List.mem_of_head? m))
  have nil_ : s.reg 5=.nil := (keep 5 (by decide) (by decide)).trans ((ent.ports 5 (by decide)).trans post.ports.2.2.2.2.2.2.2.2.2.1)
  have zero : s.reg 19=.scalar 0 := (keep 19 (by decide) (by decide)).trans ((ent.ports 19 (by decide)).trans post.ports.2.2.2.2.2.2.2.2.1)
  have a : s.reg 1=name (post.guards.left.getLast?.map post.loc) := by
    rw [←List.getLast?_map];exact (keep _ (by decide) (by decide)).trans ((ent.ports _ (by decide)).trans post.ports.1)
  have b : s.reg 3=name (post.guards.right.head?.map post.loc) := by
    rw [←List.head?_map];exact (keep _ (by decide) (by decide)).trans ((ent.ports _ (by decide)).trans post.ports.2.1)
  have nreg (o : Option Point) : name (o.map post.loc)=word (o.map ent.oldCell) := by cases o <;> rfl
  have ptrLive (j) (m : j∈post.guards.right.head?.map post.loc) : j∈s.heap.keys := by
    obtain ⟨q,hq,rfl⟩ := Option.mem_map.mp m;exact Retained.read_live (oldrow q (rp q (List.mem_of_head? hq))).1
  have wr : (optionalWrite 3 5 5).exec s=some u := by
    change (optionalWrite 3 5 5).exec s=some {s with heap:=(Edit.mk (post.guards.right.head?.map post.loc) 5 .nil).apply s.heap}
    simpa only [nil_] using optional_exec (v:=5) (f:=5) b nil_ ptrLive
  have run : openGap.exec v=some u := by
    exact wr
  have sc := ent.scene.copy (v:=s) rfl (fun g => keep _ (by cases g <;> decide) (by cases g <;> decide))
    (fun g f => keep _ (by cases g <;> cases f <;> decide) (by cases g <;> cases f <;> decide))
  have rows : Retarget.RetiredRows I J s.heap post.loc [] [] 4 := by
    refine ⟨by simp [empty],by simp,?_,trivial,trivial⟩
    intro rev q m;cases rev <;> simp at m
  have v0 : Prepared W I J p s := ⟨sc,ent.contacts,fun q h => ⟨rfl,rfl,oldrow q h⟩,rows,
    ⟨rfl,rfl,a.trans (nreg _),b.trans (nreg _),nil_,zero⟩,left,right⟩
  have keys : u.heap.keys=s.heap.keys := Edit.keys ..
  have rd (j) (f : Fin 9) (safe : f≠5) : read u.heap j f=read s.heap j f := Edit.read_same _ _ _ _ (.inr safe)
  have contact := ent.contacts.copy (k:=u.heap) (fun _ _ => rd _ _ (by decide)) (fun _ _ => rd _ _ (by decide))
    (fun _ _ _ => rd _ _ (by decide)) (fun _ _ _ h => keys ▸ h)
  have prep := v0.keep (t:=u) keys (fun j f h => rd j f (by
    rcases h with ⟨g,_,m⟩|⟨g,b,_,m⟩|⟨_,m⟩|⟨c,_,m⟩|⟨c,_,m⟩|⟨q,_,m⟩
    all_goals first | rcases m with ⟨_,rfl⟩|⟨_,rfl|rfl⟩ <;> decide | simp [W,BridgeEntry.gapContext] at m; omega))
    (fun _ _ => rfl) (fun _ => ⟨rd _ _ (by decide),rd _ _ (by decide)⟩) contact
  have mapped (o : Option Point) : (o.map ent.oldCell).map Cell.point=o := by cases o <;> rfl
  exact ⟨(Script.sound _ 5 run).1,prep,mapped _,mapped _⟩

end DCH.Merger.Physical.PaperReplace
