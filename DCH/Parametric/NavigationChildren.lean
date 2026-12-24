module

public import DCH.Parametric.PagePackMachine
public import DCH.Machine.ArenaProjection
import Mathlib.Tactic

/-! Splice a driver's persistent ordered child list after a child split.
The physical search follows descriptor pointers until it encounters the
edited child, then allocates exactly one list cell. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationChildren
open PointerMachine Arena HeapFrame BTree BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open PageEditMachine (Ref Kept)
open PagePackMachine (Forest)
open scoped Classical

structure Cell where
  address : ℕ
  descriptor : ℕ

def start : List Cell → Word
  | [] => .nil
  | c::_ => .ptr c.address

def cellRow (desc : ℕ) (next : Word) : Fin 6→Word := ![.ptr desc,next,.nil,.nil,.nil,.nil]
def cells (xs : List Cell) := xs.map Cell.address

def RowsAt (h : Rows 6) : List Cell→Prop
  | [] => True
  | c::cs => h.lookup c.address=some (cellRow c.descriptor (start cs)) ∧ RowsAt h cs

structure Spine (h : Rows 6) (xs : List Cell) : Prop where
  unique : (cells xs).Nodup
  chain : RowsAt h xs

theorem RowsAt.live {h xs} (ok : RowsAt h xs) {c} (mem : c∈xs) : c.address∈h.keys := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl|tail
    · exact Finmap.mem_of_lookup_eq_some ok.1
    · exact ih ok.2 tail

theorem RowsAt.move {h k xs} (ok : RowsAt h xs) (frame : ∀c∈xs,k.lookup c.address=h.lookup c.address) : RowsAt k xs := by
  induction xs with
  | nil => trivial
  | cons c cs ih => exact ⟨(frame _ List.mem_cons_self).trans ok.1,ih ok.2 (fun j mem => frame j (List.mem_cons_of_mem _ mem))⟩

/-- Read the child-descriptor stream expected by the numeric packing routine. -/
theorem forest {α : Type} (addr : α→ℕ) {h : Rows 6} (cs : List Cell) (xs : List (RecordKeys.Item α))
    (chain : RowsAt h cs) (refs : List.Forall₂ (fun c e => Ref addr (Arena.project h) (.tip e) c.descriptor) cs xs) :
    Forest addr (Arena.project h) (start cs) (xs.map RecordKeys.Page.tip) := by
  induction refs with
  | nil => exact .nil
  | @cons c x cs xs ref _ ih =>
    have row : (Arena.project (F:=4) h).lookup c.address=some (PagePackMachine.listRow c.descriptor (start cs)) := by
      rw [Arena.project_lookup,chain.1];apply congrArg some;funext j;fin_cases j <;> rfl
    exact .cons row ref (ih chain.2)

abbrev Mem := PointerMachine.Store 47 6
abbrev Code := Script 47 6

def flag : Code := .branch (.equal 21 0) (set 22 0) (assign (.clear 22))
def initial : Code := .seq (ops [.read 45 3 46,.read 46 4 17,.assignment (.copy 17 20),.read 20 0 21,.assignment (.clear 23)]) flag
def advance : Code := .seq (ops [.read 20 1 20,.read 20 0 21]) flag
def loop := Routine.repeatWhile (.equal 22 23) 0 (advance.code 0)
def patch : Code := ops [.read 20 1 3,.write 24 0 2,.write 24 1 3,.write 20 0 1,.write 20 1 24]
def program := Routine.seq 0 (initial.code 0) (.seq 0 loop (.seq 0 (blankPtr (R:=43) (F:=4) 24) (patch.code 0)))

def marker (x sought : ℕ) : Word := if x=sought then .scalar 0 else .nil
private theorem flag_exec (s : Mem) (a q : ℕ) (cur : s.reg 21=.ptr a) (key : s.reg 0=.ptr q) :
    flag.exec s=some (s.put 22 (marker a q)) := by
  by_cases eq : a=q <;> simp [flag,marker,Script.exec,Comparison.target,Merger.Physical.BridgeCode.set,assign,Atom.exec,Assignment.eval,cur,key,eq]

def ready (s : Mem) (q : ℕ) (c : Cell) := s.reg 20=.ptr c.address ∧ s.reg 22=marker c.descriptor q ∧ s.reg 23=.nil ∧ s.reg 0=.ptr q

private theorem loop_runs (s : Mem) (prefix_ : List Cell) (c : Cell) (tail : List Cell)
    (rows : RowsAt s.heap (prefix_++c::tail)) (before : ∀b∈prefix_,b.descriptor≠c.descriptor)
    (reg : ready s c.descriptor ((prefix_++[c]).head (by simp))) :
    ∃ t,loop.Runs s t (9*prefix_.length+1) s.size ∧ t.heap=s.heap ∧ t.reg 20=.ptr c.address ∧
      ∀j : Fin 47,j≠20 → j≠21 → j≠22 → t.reg j=s.reg j := by
  induction prefix_ generalizing s with
  | nil =>
    have done_ : (Comparison.equal 22 23).target s=some false := by simp [Comparison.target,reg.2.1,reg.2.2.1,marker]
    exact ⟨s,(Routine.while_done (reg:=0) (body:=advance.code 0) done_).mono (by decide) le_rfl,rfl,reg.1,fun _ _ _ _ => rfl⟩
  | cons b bs ih =>
    let next := ((bs++[c]).head (by simp))
    have ptr : start (bs++c::tail)=.ptr next.address := by cases bs <;> rfl
    have headRow : ∃r,s.heap.lookup next.address=some r ∧ r 0=.ptr next.descriptor := by
      cases bs with
      | nil => exact ⟨_,rows.2.1,rfl⟩
      | cons _ _ => exact ⟨_,rows.2.1,rfl⟩
    obtain ⟨r,read,fst⟩ := headRow
    let v := (s.put 20 (.ptr next.address)).put 21 (.ptr next.descriptor)
    let m := v.put 22 (marker next.descriptor c.descriptor)
    have enter : (Comparison.equal 22 23).target s=some true := by
      simp [Comparison.target,reg.2.1,reg.2.2.1,marker,before b List.mem_cons_self]
    have args : (ops [.read 20 1 20,.read 20 0 21] : Code).exec s=some v := by
      simp [ops,Script.exec,Atom.exec,reg.1,rows.1,cellRow,ptr,Store.put,Function.update,read,fst,v]
    have step : advance.exec s=some m := by simp only [advance,Script.exec,args,Option.bind_some];exact flag_exec v _ _ rfl reg.2.2.2
    obtain ⟨t,end_,heap,found,pass⟩ := ih m rows.2 (fun j mem => before j (List.mem_cons_of_mem _ mem)) ⟨rfl,rfl,reg.2.2⟩
    have run := Routine.while_step enter (advance.sound 0 step).1 end_
    refine ⟨t,run.mono ?_ (by change max (max s.size s.size) (max s.size s.size)≤s.size;omega),heap,found,?_⟩
    · change 7+2+(9*bs.length+1)≤9*(b::bs).length+1;simp;omega
    · intro j a b h
      exact (pass j a b h).trans (by simp [m,v,Store.put,Function.update_of_ne,a,b,h])

private theorem splice {h k : Rows 6} (xs : List Cell) (c : Cell) (ys : List Cell) (left right g : ℕ)
    (src : Spine h (xs++c::ys)) (fresh : g∉h.keys)
    (old : k.lookup c.address=some (cellRow left (.ptr g))) (new_ : k.lookup g=some (cellRow right (start ys)))
    (frame : ∀i,i≠c.address → i≠g → k.lookup i=h.lookup i) :
    Spine k (xs++⟨c.address,left⟩::⟨g,right⟩::ys) := by
  have known {j} (mem : j∈cells (xs++c::ys)) : j∈h.keys := by
    obtain ⟨b,hit,rfl⟩ := List.mem_map.mp mem;exact src.chain.live hit
  have free : g∉cells (xs++c::ys) := fun h => fresh (known h)
  have unique : (cells (xs++⟨c.address,left⟩::⟨g,right⟩::ys)).Nodup := by
    have ns := src.unique
    simp only [cells,List.map_append,List.map_cons,List.nodup_append,List.nodup_cons] at ns free ⊢
    simp only [List.mem_append,List.mem_cons,not_or] at free
    refine ⟨ns.1,⟨by rw [List.mem_cons,not_or];exact ⟨fun eq => free.2.1 eq.symm,ns.2.1.1⟩,free.2.2,ns.2.1.2⟩,?_⟩
    intro a ax b bx
    rcases List.mem_cons.mp bx with rfl|other
    · exact ns.2.2 a ax _ List.mem_cons_self
    rcases List.mem_cons.mp other with rfl|last_
    · exact fun eq => free.1 (eq ▸ ax)
    · exact ns.2.2 a ax _ (List.mem_cons_of_mem _ last_)
  refine ⟨unique,?_⟩
  clear known free unique
  induction xs with
  | nil =>
    simp only [List.nil_append] at src ⊢
    refine ⟨old,new_,src.chain.2.move ?_⟩
    intro b mem
    have no : c.address∉cells ys := (List.nodup_cons.mp src.unique).1
    have hit : b.address∈cells ys := List.mem_map_of_mem mem
    exact frame _ (fun e => no (e ▸ hit)) (fun e => fresh (e ▸ src.chain.2.live mem))
  | cons b xs ih =>
    have tail : Spine h (xs++c::ys) := ⟨(List.nodup_cons.mp src.unique).2,src.chain.2⟩
    have not_ := (List.nodup_cons.mp src.unique).1
    have ca : c.address∈cells (xs++c::ys) := List.mem_map_of_mem (List.mem_append_right _ List.mem_cons_self)
    have next : start (xs++⟨c.address,left⟩::⟨g,right⟩::ys)=start (xs++c::ys) := by cases xs <;> rfl
    refine ⟨?_,?_⟩
    · change k.lookup b.address=some (cellRow b.descriptor (start (xs++⟨c.address,left⟩::⟨g,right⟩::ys)))
      rw [next];exact (frame b.address (fun eq => not_ (eq.symm ▸ ca)) (fun eq => fresh (eq ▸ src.chain.live List.mem_cons_self))).trans src.chain.1
    · exact ih tail

theorem splice_runs (s : Mem) (xs : List Cell) (c : Cell) (ys : List Cell) (left right r d : ℕ)
    (src : Spine s.heap (xs++c::ys)) (before : ∀b∈xs,b.descriptor≠c.descriptor)
    (page : ∃ p,s.heap.lookup r=some p ∧ p 3=.ptr d)
    (list : ∃ m,s.heap.lookup d=some m ∧ m 4=start (xs++c::ys))
    (resident : s.reg 45=.ptr r) (target : s.reg 0=.ptr c.descriptor)
    (first : s.reg 1=.ptr left) (second : s.reg 2=.ptr right) :
    ∃ t g,program.Runs s t (9*xs.length+32) (s.size+1) ∧ t.size=s.size+1 ∧ g∉s.heap.keys ∧
      Spine t.heap (xs++⟨c.address,left⟩::⟨g,right⟩::ys) ∧ t.reg 17=start (xs++⟨c.address,left⟩::⟨g,right⟩::ys) ∧
      t.reg 40=s.reg 40 ∧ t.reg 26=s.reg 26 ∧ t.reg 45=.ptr r ∧ t.heap.keys=insert g s.heap.keys ∧
      (∀j,j≠c.address → j≠g → t.heap.lookup j=s.heap.lookup j) ∧
      Arena.clearedRows t.heap (cells (xs++⟨c.address,left⟩::⟨g,right⟩::ys))=Arena.clearedRows s.heap (cells (xs++c::ys)) := by
  obtain ⟨p,pr,edge⟩ := page
  obtain ⟨h,hr,listHead⟩ := list
  let b := (xs++[c]).head (by simp)
  have hd : start (xs++c::ys)=.ptr b.address := by cases xs <;> rfl
  have row : ∃ v,s.heap.lookup b.address=some v ∧ v 0=.ptr b.descriptor := by
    cases xs with
    | nil => exact ⟨_,src.chain.1,rfl⟩
    | cons _ _ => exact ⟨_,src.chain.1,rfl⟩
  obtain ⟨brow,br,bval⟩ := row
  let v := (((((s.put 46 (.ptr d)).put 17 (.ptr b.address)).put 20 (.ptr b.address)).put 21 (.ptr b.descriptor)).put 23 .nil)
  let m := v.put 22 (marker b.descriptor c.descriptor)
  have start_ : initial.exec s=some m := by
    have init : (ops [.read 45 3 46,.read 46 4 17,.assignment (.copy 17 20),.read 20 0 21,.assignment (.clear 23)] : Code).exec s=some v := by
      simp [ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,v,resident,pr,edge,hr,listHead,hd,br,bval]
    simp only [initial,Script.exec,init,Option.bind_some];exact flag_exec v _ _ rfl target
  obtain ⟨u,search,uh,found,pass⟩ := loop_runs m xs c ys src.chain before ⟨rfl,rfl,rfl,target⟩
  let g := u.heap.keys.sup Nat.succ
  have fresh : g∉u.heap.keys := fun mem => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) mem)
  let a : Mem := ⟨Function.update u.reg 24 (.ptr g),u.heap.insert g (fun _=>.nil)⟩
  have hit : s.heap.lookup c.address=some (cellRow c.descriptor (start ys)) := by
    have take_ {hh : Rows 6} (bs : List Cell) (chain : RowsAt hh (bs++c::ys)) : hh.lookup c.address=some (cellRow c.descriptor (start ys)) := by
      induction bs with | nil => exact chain.1 | cons b bs ih => exact ih chain.2
    exact take_ xs src.chain
  have uh' : u.heap=s.heap := uh
  have ne : c.address≠g := fun eq => fresh (eq ▸ (uh' ▸ Finmap.mem_of_lookup_eq_some hit))
  let new_ := cellRow right (start ys)
  let old_ := cellRow left (.ptr g)
  let t : Mem := ⟨Function.update a.reg 3 (start ys),(u.heap.insert g new_).insert c.address old_⟩
  have born : Function.update (Function.update (fun _ : Fin 6 => Word.nil) 0 (.ptr right)) 1 (start ys)=new_ := by funext j;fin_cases j <;> rfl
  have edit : Function.update (Function.update (cellRow c.descriptor (start ys)) 0 (.ptr left)) 1 (.ptr g)=old_ := by funext j;fin_cases j <;> rfl
  have operate : patch.exec a=some t := by
    have oldLeft : a.reg 1=.ptr left := (pass 1 (by decide) (by decide) (by decide)).trans first
    have oldRight : a.reg 2=.ptr right := (pass 2 (by decide) (by decide) (by decide)).trans second
    have field : cellRow c.descriptor (start ys) 1=start ys := rfl
    simp [patch,ops,Script.exec,Atom.exec,Store.put,a,show u.reg 20=.ptr c.address from found,show u.reg 1=.ptr left from oldLeft,show u.reg 2=.ptr right from oldRight,
        Finmap.lookup_insert_of_ne _ ne,show u.heap.lookup c.address=some (cellRow c.descriptor (start ys)) from uh' ▸ hit,field,born,edit,
        t]
  have keys : t.heap.keys=insert g s.heap.keys := by
    ext i;by_cases eq : i=c.address
    · subst i;simp [t,Finmap.mem_keys,Finmap.mem_of_lookup_eq_some hit]
    · simp [t,Finmap.mem_keys,uh',eq]
  have sf : g∉s.heap.keys := uh' ▸ fresh
  have change_ (j) (n : j≠c.address) (ng : j≠g) : t.heap.lookup j=s.heap.lookup j :=
    (Finmap.lookup_insert_of_ne _ n).trans ((Finmap.lookup_insert_of_ne _ ng).trans (congrArg (Finmap.lookup j) uh'))
  have owned := splice xs c ys left right g src sf (show t.heap.lookup c.address=some old_ from Finmap.lookup_insert _)
    (show t.heap.lookup g=some new_ from (Finmap.lookup_insert_of_ne _ ne.symm).trans (Finmap.lookup_insert _)) change_
  have sz : t.size=s.size+1 := by change t.heap.keys.card=s.heap.keys.card+1;rw [keys,Finset.card_insert_of_notMem sf]
  have asz : a.size=s.size+1 := by
    change (u.heap.insert g _).keys.card=s.heap.keys.card+1
    have k : (u.heap.insert g (fun _=>Word.nil)).keys=insert g s.heap.keys := by ext j;simp [uh',Finmap.mem_keys]
    rw [k,Finset.card_insert_of_notMem sf]
  have us : u.size=s.size := congrArg (fun row : Rows 6 => row.keys.card) uh'
  have tr := Routine.seq_runs 0 (initial.sound 0 start_).1 (Routine.seq_runs 0 search (Routine.seq_runs 0 (blankPtr_runs (R:=43) (F:=4) u 24) (patch.sound 0 operate).1))
  have next : start (xs++⟨c.address,left⟩::⟨g,right⟩::ys)=.ptr b.address := by cases xs <;> rfl
  refine ⟨t,g,tr.mono ?_ ?_,sz,sf,owned,?_,pass 40 (by decide) (by decide) (by decide),pass 26 (by decide) (by decide) (by decide),(pass 45 (by decide) (by decide) (by decide)).trans resident,keys,change_,?_⟩
  · change 13+1+(9*xs.length+1+1+(1+1+10))≤9*xs.length+32;omega
  · change max s.size (max s.size (max (u.size+1) a.size))≤s.size+1;omega
  · rw [next];exact pass 17 (by decide) (by decide) (by decide)
  · apply Finmap.ext_lookup;intro j
    rw [Arena.clearedRows_lookup,Arena.clearedRows_lookup]
    have both : j∈cells (xs++⟨c.address,left⟩::⟨g,right⟩::ys) ↔ j=g ∨ j∈cells (xs++c::ys) := by
      simp only [cells,List.map_append,List.map_cons,List.mem_append,List.mem_cons];tauto
    by_cases inside : j∈cells (xs++c::ys)
    · rw [ite_eq_left (both.mpr (.inr inside)),ite_eq_left inside]
    · rw [ite_eq_right inside]
      by_cases eq : j=g
      · rw [ite_eq_left (both.mpr (.inl eq)),eq,Finmap.lookup_eq_none.mpr (fun (h : g∈s.heap) => sf (Finmap.mem_keys.mpr h))]
      · have nc : j≠c.address := fun eq' => inside (eq' ▸ List.mem_map_of_mem (List.mem_append_right _ List.mem_cons_self))
        rw [ite_eq_right (fun bad => (both.mp bad).elim eq inside),change_ _ nc eq]

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationChildren
