module

public import DCH.Parametric.PageEditMachine
public import DCH.Parametric.BaseQuerySnapshot
import Mathlib.Tactic

/-! Publish an edited routing page at its stable resident address. The
vertical and contact indexes share the heap and survive the pointer
write, including when they belong to the edited resident itself. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.PagePublicationMachine
open BTree BTree.Addressed.DirectoryMachine PointerMachine Merger.Physical.BridgeCode PageEditMachine
open FingerTree.ReadCode.Block (Heap)
open scoped Classical

abbrev Mem := PointerMachine.Store (20+1) 4
abbrev Code := Script (20+1) 4

/-- The first field of an outer resident is a page pointer or null. Its
second field points to its vertical index. -/
structure Header (r : Words) : Prop where
  page : ∀ x : ℝ, r 0≠.scalar x
  vertical : ∃ v, r 1=.ptr v

def redirected (h : Heap 4) (a : ℕ) (hdr : Words) (target : ℕ) :=
  h.insert a (Function.update hdr 0 (.ptr target))

private theorem elsewhere {h : Heap 4} {a i hdr r} (old : h.lookup a=some hdr)
    (hit : h.lookup i=some r) (apart : r≠hdr) (target : ℕ) : (redirected h a hdr target).lookup i=some r := by
  have ne : i≠a := fun eq => apart (Option.some.inj ((eq ▸ hit).symm.trans old))
  exact (Finmap.lookup_insert_of_ne _ ne).trans hit

theorem dir_keep {α : Type*} {handle : Child α → ℕ} {h a hdr d i}
    (old : h.lookup a=some hdr) (fields : Header hdr) (target : ℕ) (rep : Stored handle h d i) :
    Stored handle (redirected h a hdr target) d i := by
  obtain ⟨b,ptr⟩ := fields.vertical
  induction rep with
  | tip cell =>
    apply Stored.tip (elsewhere old cell ?_ target)
    intro eq; have no := (congrFun eq 1).trans ptr; contradiction
  | fork cut value cell _ _ l r =>
    apply Stored.fork cut value (elsewhere old cell ?_ target) l r
    intro eq; have no := (congrFun eq 1).trans ptr; contradiction

private theorem ct_keep {h : Heap 4} {a hdr t best i} (old : h.lookup a=some hdr) (fields : Header hdr)
    (target : ℕ) (rep : Incremental.ContactMachine.Stored h t best i) :
    Incremental.ContactMachine.Stored (redirected h a hdr target) t best i := by
  induction rep with
  | @nil best i cell =>
    apply Incremental.ContactMachine.Stored.nil (elsewhere old cell ?_ target)
    intro e
    have z := congrFun e 0
    cases best <;> exact fields.page 0 z.symm
  | @node _ _ v _ _ _ _ _ _ cell data _ _ l r =>
    apply Incremental.ContactMachine.Stored.node (elsewhere old cell ?_ target) (elsewhere old data ?_ target) l r
    · intro e;exact fields.page 1 (congrFun e 0).symm
    · intro e;exact fields.page v.point.1 (congrFun e 0).symm

private theorem headerField {h : Heap 4} {a hdr i r} (old : h.lookup a=some hdr) (target : ℕ)
    (lk : h.lookup i=some r) :
    ∃ r', (redirected h a hdr target).lookup i=some r' ∧ ∀ f≠0,r' f=r f := by
  by_cases eq : i=a
  · subst i;rw [old] at lk;obtain rfl := Option.some.inj lk
    exact ⟨_,Finmap.lookup_insert _,fun f hf => Function.update_of_ne hf ..⟩
  · exact ⟨_,(Finmap.lookup_insert_of_ne _ eq).trans lk,fun _ _ => rfl⟩

theorem vertical_keep {h : Heap 4} {a hdr i S} (old : h.lookup a=some hdr) (fields : Header hdr)
    (target : ℕ) (ready : Incremental.VerticalMachine.At h i S) :
    Incremental.VerticalMachine.At (redirected h a hdr target) i S := by
  obtain ⟨t,b,d,r,geom,lk,link,rep⟩ := ready
  obtain ⟨r',new_,eq⟩ := headerField old target lk
  refine ⟨t,b,d,r',geom,new_,(eq 1 (by decide)).trans link,dir_keep old fields target rep.stored,
    rep.height,fun x => elsewhere old (rep.returns x) ?_ target⟩
  intro e
  obtain ⟨v,ptr⟩ := fields.vertical
  have no := (congrFun e 1).trans ptr
  cases p : Incremental.VerticalMachine.answer t x none <;> simp [p,Incremental.VerticalMachine.payload,row] at no

theorem contact_keep {h : Heap 4} {a hdr i t} (old : h.lookup a=some hdr) (fields : Header hdr)
    (target : ℕ) (ready : Incremental.ContactMachine.AtTree h i t) :
    Incremental.ContactMachine.AtTree (redirected h a hdr target) i t := by
  obtain ⟨b,r,lk,link,rep⟩ := ready
  obtain ⟨r',new_,eq⟩ := headerField old target lk
  exact ⟨b,r',new_,(eq 2 (by decide)).trans link,ct_keep old fields target rep⟩

def publish : Code := ops [.read 0 2 1,.write 20 0 1,.assignment (.copy 20 0)]

def edit : Routine (20+1) 4 := .seq 0 (replace.bank 1) (publish.code 0)

structure Published {α : Type} (addr : α → ℕ) (old new_ : Heap 4) (id : ℕ) (hdr : Words)
    (p : RecordKeys.Page α) : Prop where
  page : ∃ root,new_.lookup id=some (Function.update hdr 0 (.ptr root)) ∧
    Stored (fun c => addr c.data) new_ (QueryPageMachine.directory p) root
  frame : ∀ i≠id, ∀ r, old.lookup i=some r → new_.lookup i=some r
  vertical : ∀ i S, Incremental.VerticalMachine.At old i S → Incremental.VerticalMachine.At new_ i S
  contact : ∀ i t, Incremental.ContactMachine.AtTree old i t → Incremental.ContactMachine.AtTree new_ i t

/-- Install a changed child in its stable outer resident, reconstructing
the directory recorded by the update zipper. The resulting header serves
the query machines directly. Both resident indexes are preserved across
the write, as are every other allocated caller record and its contents. -/
theorem edit_runs {α : Type} (addr : α → ℕ) (s : Mem) (g : ℕ) (st : RecordKeys.Store α)
    (focus : RecordKeys.Page.Focus α) (e : RecordKeys.Item α) {lo hi w a hdr}
    (old : s.heap.lookup a=some hdr) (fields : Header hdr) (dest : s.reg 20=.ptr a)
    (lk : s.heap.lookup lo=some (keyRow (QueryPageMachine.endpoint e.lo)))
    (rk : s.heap.lookup hi=some (keyRow (QueryPageMachine.endpoint e.hi)))
    (low : s.reg 2=.ptr lo) (high : s.reg 3=.ptr hi) (child : s.reg 4=.ptr (addr e.data))
    (frames : Frames addr s.heap w focus.path) (cursor : s.reg 16=w) :
    ∃ u p, edit.Runs s u (120*focus.path.length+37) (s.size+2*(focus.path.length+1)) ∧
      (st.repair g focus (.one e)).ret=.one ⟨st.arity,p⟩ ∧ u.reg 0=.ptr a ∧
      Published addr s.heap u.heap a hdr p ∧ u.size=s.size+2*(focus.path.length+1) := by
  obtain ⟨m,i,p,run,res,ref,tree,keep,size⟩ :=
    replace_runs addr s.base g st focus e lk rk low high child frames cursor
  let v := m.extend s.extra
  have ed := replace.bank_runs s.extra run
  rw [Store.extend_base] at ed
  have dest' : v.reg 20=.ptr a := dest
  have atRef : v.reg 0=.ptr i := ref
  obtain ⟨l,h,root,head,_,_,dir⟩ := tree.read
  have ov : v.heap.lookup a=some hdr := keep _ _ old
  let out := redirected v.heap a hdr root
  let u : Mem := ⟨Function.update (Function.update v.reg 1 (.ptr root)) 0 (.ptr a),out⟩
  have ev : publish.exec v=some u := by
    simp [publish,ops,Script.exec,Atom.exec,Assignment.eval,atRef,dest',show v.heap.lookup i=_ from head,
      descRow,row,Store.put,Function.update,ov,u,out,redirected]
  obtain ⟨write,sz⟩ := publish.sound 0 ev
  have vz : v.size=s.size+2*(focus.path.length+1) := size
  have walk := Routine.seq_runs 0 ed write
  refine ⟨u,p,walk.mono (by change _+1+6≤_;omega) (by change max (s.size+_) v.size≤_;rw [vz];simp),res,rfl,
    ⟨⟨root,Finmap.lookup_insert _,dir_keep ov fields root dir⟩,?_,?_,?_⟩,sz.trans vz⟩
  · intro j ne r hit;exact (Finmap.lookup_insert_of_ne _ ne).trans (keep _ _ hit)
  · intro j S rep;exact vertical_keep ov fields root (rep.mono keep)
  · intro j t rep;exact contact_keep ov fields root (rep.mono keep)

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.PagePublicationMachine
