module

public import DCH.Parametric.PageInsertMachine
public import DCH.Parametric.PagePublicationMachine
import Mathlib.Tactic

/-! Publish a repaired directory into a resident and construct its child
entry for the next level. The stable record simultaneously retains its
query root, its two secondary indexes, and a tip describing the updated
extents for its parent. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.PageResidentMachine
open PointerMachine BTree BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open PageEditMachine (Kept Ref Words keyRow descRow)
open FingerTree.ReadCode.Block (Heap)
open scoped Classical

abbrev Mem := PointerMachine.Store 32 4
abbrev Code := Script 32 4

structure Header (r : Words) : Prop extends PagePublicationMachine.Header r where
  distinct : ∀ l u d,r≠descRow l u d

def installed (r : Words) (query desc : ℕ) : Words :=
  Function.update (Function.update r 0 (.ptr query)) 3 (.ptr desc)

theorem Header.install {r : Words} (ok : Header r) (query desc : ℕ) : Header (installed r query desc) := by
  refine ⟨⟨fun x => by change Word.ptr query≠Word.scalar x;simp,ok.vertical⟩,?_⟩
  intro a b c eq;have e := congrFun eq 3;cases e

private theorem elsewhere {h : Heap 4} {a i old r} (hit : h.lookup a=some old)
    (read : h.lookup i=some r) (apart : r≠old) (q : Words) : (h.insert a q).lookup i=some r := by
  have ne : i≠a := fun e => apart (Option.some.inj ((e ▸ read).symm.trans hit))
  exact (Finmap.lookup_insert_of_ne _ ne).trans read

private theorem routes {α : Type*} {handle : Child α→ℕ} {h a old d i} (hit : h.lookup a=some old)
    (typed : Header old) (q : Words) (rep : Stored handle h d i) : Stored handle (h.insert a q) d i := by
  obtain ⟨v,ptr⟩ := typed.vertical
  induction rep with
  | tip read =>
    apply Stored.tip (elsewhere hit read ?_ q);intro eq;have bad := (congrFun eq 1).trans ptr;cases bad
  | fork cut ok read _ _ left right =>
    apply Stored.fork cut ok (elsewhere hit read ?_ q) left right;intro eq;have bad := (congrFun eq 1).trans ptr;cases bad

theorem ref_keep {α : Type} {addr : α→ℕ} {h a old p i} (hit : h.lookup a=some old) (typed : Header old)
    (q : Words) (ref : Ref addr h p i) : Ref addr (h.insert a q) p i := by
  obtain ⟨lo,hi,root,rd,low,high,tree⟩ := ref.read
  obtain ⟨v,ptr⟩ := typed.vertical
  have key {r : Ratio} : keyRow r≠old := by intro eq;have bad := (congrFun eq 1).trans ptr;cases bad
  exact ⟨lo,hi,root,elsewhere hit rd (Ne.symm (typed.distinct lo hi root)) q,elsewhere hit low key q,
    elsewhere hit high key q,routes hit typed q tree⟩

private theorem contacts {h a old t best i} (hit : h.lookup a=some old) (typed : Header old)
    (q : Words) (rep : Incremental.ContactMachine.Stored h t best i) : Incremental.ContactMachine.Stored (h.insert a q) t best i := by
  induction rep with
  | @nil best i read =>
    apply Incremental.ContactMachine.Stored.nil (elsewhere hit read ?_ q)
    intro eq;have e := congrFun eq 0;cases best <;> exact typed.page 0 e.symm
  | @node _ _ v _ _ _ _ _ _ cell data _ _ l r =>
    apply Incremental.ContactMachine.Stored.node (elsewhere hit cell ?_ q) (elsewhere hit data ?_ q) l r
    · intro eq;exact typed.page 1 (congrFun eq 0).symm
    · intro eq;exact typed.page v.point.1 (congrFun eq 0).symm

private theorem headerSlots {h : Heap 4} {a old i r} (hit : h.lookup a=some old) (q d : ℕ)
    (read : h.lookup i=some r) :
    ∃ z,(h.insert a (installed old q d)).lookup i=some z ∧ z 1=r 1 ∧ z 2=r 2 := by
  by_cases eq : i=a
  · subst i;rw [hit] at read;obtain rfl := Option.some.inj read
    exact ⟨_,Finmap.lookup_insert _,rfl,rfl⟩
  · exact ⟨_,(Finmap.lookup_insert_of_ne _ eq).trans read,rfl,rfl⟩

theorem vertical_keep {h : Heap 4} {a old i S} (hit : h.lookup a=some old) (typed : Header old)
    (q d : ℕ) (rep : Incremental.VerticalMachine.At h i S) :
    Incremental.VerticalMachine.At (h.insert a (installed old q d)) i S := by
  obtain ⟨t,b,dir,hdr,ok,lk,ptr,wf⟩ := rep
  obtain ⟨z,read,one,_⟩ := headerSlots hit q d lk
  refine ⟨t,b,dir,z,ok,read,one.trans ptr,routes hit typed _ wf.stored,wf.height,
    fun x => elsewhere hit (wf.returns x) ?_ _⟩
  intro eq;obtain ⟨j,val⟩ := typed.vertical
  have bad := (congrFun eq 1).trans val
  cases p : Incremental.VerticalMachine.answer t x none <;> simp [p,Incremental.VerticalMachine.payload,row] at bad

theorem contact_keep {h : Heap 4} {a old i t} (hit : h.lookup a=some old) (typed : Header old)
    (q d : ℕ) (rep : Incremental.ContactMachine.AtTree h i t) :
    Incremental.ContactMachine.AtTree (h.insert a (installed old q d)) i t := by
  obtain ⟨b,r,lk,link,tree⟩ := rep
  obtain ⟨z,read,_,two⟩ := headerSlots hit q d lk
  exact ⟨b,z,read,two.trans link,contacts hit typed _ tree⟩

def prepare : Code := ops [.read 0 0 2,.read 0 1 3,.read 0 2 18,.assignment (.copy 20 4)]
def publish : Code := ops [.write 20 0 18,.write 20 3 0,.assignment (.copy 20 0)]
def program : Routine 32 4 := .seq 0 (prepare.code 0) (.seq 0 (PageEditMachine.tip.bank 16) (publish.code 0))

def item {α β : Type} (node : β) (p : RecordKeys.Page α) : RecordKeys.Item β := ⟨node,p.low,p.high⟩

structure Resident {α β : Type} (child : α→ℕ) (parent : β→ℕ) (h : Heap 4) (node : β) (p : RecordKeys.Page α) : Prop where
  read : ∃ hdr root desc,h.lookup (parent node)=some hdr ∧ Header hdr ∧ hdr 0=.ptr root ∧ hdr 3=.ptr desc ∧
    Stored (fun c => child c.data) h (QueryPageMachine.directory p) root ∧ Ref parent h (.tip (item node p)) desc

theorem Resident.indexed {α β : Type} {child : α→ℕ} {parent : β→ℕ} {h node p}
    (rep : Resident child parent h node p) : PageCollectMachine.Indexed parent h (.tip (item node p)) := by
  intro e mem;obtain rfl : e=item node p := by simpa [PageCollectMachine.items] using mem
  obtain ⟨hdr,root,desc,read,_,_,link,_,ref⟩ := rep.read
  exact ⟨hdr,desc,read,link,ref⟩

structure Effect (h k : Heap 4) (i : ℕ) : Prop where
  frame : ∀j≠i,∀ r,h.lookup j=some r → k.lookup j=some r
  refs : ∀ {γ : Type} {addr : γ→ℕ} {p j},Ref addr h p j → Ref addr k p j
  dirs : ∀ {γ : Type} {addr : Child γ→ℕ} {d i},Stored addr h d i → Stored addr k d i
  vertical : ∀ j S,Incremental.VerticalMachine.At h j S → Incremental.VerticalMachine.At k j S
  contact : ∀ j t,Incremental.ContactMachine.AtTree h j t → Incremental.ContactMachine.AtTree k j t

theorem Effect.resident {α β : Type} {child : α→ℕ} {parent : β→ℕ} {h k a node p}
    (eff : Effect h k a) (ne : parent node≠a)
    (rep : Resident child parent h node p) :
    Resident child parent k node p := by
  obtain ⟨hdr,q,d,rd,fields,root,key,dir,ref⟩ := rep.read
  exact ⟨hdr,q,d,eff.frame _ ne _ rd,fields,root,key,eff.dirs dir,eff.refs ref⟩

/-- Publish the query directory and cache its new extrema in the tip
consumed by the next parent repair. Both physical query indexes and any
other page descriptors survive. -/
theorem publish_runs {α β : Type} (child : α→ℕ) (parent : β→ℕ) (s : Mem)
    (node : β) (p : RecordKeys.Page α) {d hdr} (ref : Ref child s.heap p d)
    (page : s.reg 0=.ptr d) (lk : s.heap.lookup (parent node)=some hdr) (typed : Header hdr)
    (dest : s.reg 20=.ptr (parent node)) :
    ∃ u,program.Runs s u 42 (s.size+2) ∧ u.reg 0=.ptr (parent node) ∧
      Resident child parent u.heap node p ∧ Effect s.heap u.heap (parent node) ∧ u.size=s.size+2 ∧
      ∀j : Fin 32,21≤j.val → u.reg j=s.reg j := by
  obtain ⟨lo,hi,root,rd,low,high,dir⟩ := ref.read
  let t := (((s.put 2 (.ptr lo)).put 3 (.ptr hi)).put 18 (.ptr root)).put 4 (.ptr (parent node))
  have prep : prepare.exec s=some t := by
    simp [prepare,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,page,rd,dest,descRow,row,t]
  obtain ⟨v,i,tip_,ptr,out,keep,size⟩ := PageEditMachine.tip_runs parent (t.base (K:=16)) (item node p)
    low high rfl rfl rfl
  let m := v.extend (t.extra (K:=16) (R:=16))
  have walk := PageEditMachine.tip.bank_runs (t.extra (K:=16) (R:=16)) tip_
  rw [Store.extend_base] at walk
  have md : m.reg 20=.ptr (parent node) := dest
  have mr : m.reg 18=.ptr root := rfl
  have m0 : m.reg 0=.ptr i := ptr
  have old : m.heap.lookup (parent node)=some hdr := keep _ _ lk
  let new_ := installed hdr root i
  let u : Mem := ⟨Function.update m.reg 0 (.ptr (parent node)),m.heap.insert (parent node) new_⟩
  have write_ : publish.exec m=some u := by
    simp [publish,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,md,mr,m0,old,u,new_,installed]
  obtain ⟨wr,us⟩ := publish.sound 0 write_
  have ms : m.size=s.size+2 := size
  let eff : Effect s.heap u.heap (parent node) :=
    ⟨fun j n r hit => (Finmap.lookup_insert_of_ne _ n).trans (keep j r hit),
     fun r => ref_keep old typed new_ (r.mono keep),fun dir => routes old typed new_ (dir.mono keep),
     fun j S r => vertical_keep old typed root i (r.mono keep),
     fun j T r => contact_keep old typed root i (r.mono keep)⟩
  have tr := Routine.seq_runs 0 (prepare.sound 0 prep).1 (Routine.seq_runs 0 walk wr)
  refine ⟨u,tr.mono (by decide) (by change max s.size (max (s.size+2) m.size)≤_;omega),rfl,
    ⟨new_,root,i,Finmap.lookup_insert _,typed.install ..,rfl,rfl,routes old typed new_ (dir.mono keep),ref_keep old typed new_ out⟩,
    eff,us.trans ms,?_⟩
  intro j high
  have tkeep : t.reg j=s.reg j := by
    have n {k : Fin 32} (hk : k.val<21) : j≠k := fun eq => (by have := congrArg Fin.val eq;omega)
    simp [t,Store.put,Function.update_of_ne (n (k:=2) (by decide)),Function.update_of_ne (n (k:=3) (by decide)),
      Function.update_of_ne (n (k:=18) (by decide)),Function.update_of_ne (n (k:=4) (by decide))]
  have zero : j≠0 := by intro eq;have := congrArg Fin.val eq;change j.val=0 at this;omega
  change Function.update m.reg 0 _ j=s.reg j
  rw [Function.update_of_ne zero,←tkeep]
  let z : Fin 16 := ⟨j.val-16,by omega⟩
  have eq : Fin.natAdd 16 z=j := Fin.ext (by change 16+(j.val-16)=_;omega)
  rw [←eq];simp only [m,Store.extend,Fin.addCases_right,Store.extra]

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.PageResidentMachine
