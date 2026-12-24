module

public import DCH.Merger.ClippedOwnerFinger
public import DCH.Merger.Machine.BridgeContinuity
import Mathlib.Tactic

/-! Decode the two clipped source thread heads at an edited occurrence.
The old public descriptor reaches the selected source's mark. Ownerless
marks name their projected vertex. A marked cut supplies its current
right boundary and the addresses of its two actual clipped endpoints. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts
open scoped Classical

/-- A generated clipped vertex stores its abscissa as a positive homogeneous pair. -/
def Column (h : Storage) (i : ℕ) (p : Point) : Prop :=
  ∃scale : ℝ,0<scale ∧ read h i 3=some (.scalar (p.1*scale)) ∧ read h i 5=some (.scalar scale)

def sourceField (d : Bool) : Fin 9 := if d then 1 else 0

def pick : Code :=
  .seq (load 171 1 172) <| .branch (.equal 172 5) (load 171 2 173)
    (.seq (load 171 0 174) <| .seq (load 172 1 175) <| .seq (load 172 6 176) <|
      .seq (assign (.arithmetic .mul 174 176 174)) <| .branch (.less 174 175) (load 172 2 173) (load 172 3 173))

def lookup (d : Bool) : Code :=
  .seq (load 49 8 170) <| .seq (load 170 (sourceField d) 171) <| .seq pick (load 173 6 174)

structure Mark (h : Storage) (d : Bool) (room : ℕ) (v : MarkedVertex) (get : Shortcut→CutGuard)
    (address : Shortcut→ℕ) (loc : Point→ℕ) where
  book : ℕ
  record : ℕ
  reference : read h room 8=some (.ptr book)
  entry : read h book (sourceField d)=some (.ptr record)
  owner : read h record 1=some (name (v.owner.map address))
  column : read h record 0=some (.scalar v.p.1)
  direct : v.owner=none → read h record 2=some (.ptr (loc v.p))
  ends : ∀k∈v.owner,let g := get k
    ∃scale : ℝ,0<scale ∧ read h (address k) 1=some (.scalar (g.hi*scale)) ∧
    read h (address k) 6=some (.scalar scale) ∧
    read h (address k) 2=some (.ptr (loc (facePoint k g.lo))) ∧
    read h (address k) 3=some (.ptr (loc (facePoint k g.hi)))

def Mark.rows {h d room v get address loc} (r : Mark h d room v get address loc) :=
  [room,r.book,r.record]++v.owner.toList.map address

def Mark.copy {h k d room v get address loc} (r : Mark h d room v get address loc)
    (preserved : ∀i∈r.rows,∀f w,read h i f=some w → read k i f=some w) : Mark k d room v get address loc where
  book := r.book
  record := r.record
  reference := preserved _ (by simp [rows]) _ _ r.reference
  entry := preserved _ (by simp [rows]) _ _ r.entry
  owner := preserved _ (by simp [rows]) _ _ r.owner
  column := preserved _ (by simp [rows]) _ _ r.column
  direct := fun h => preserved _ (by simp [rows]) _ _ (r.direct h)
  ends := fun s m => by
    have hm : address s∈r.rows := List.mem_append_right _ (List.mem_map_of_mem (Option.mem_toList.mpr m))
    obtain ⟨scale,hp,a,w,b,c⟩ := r.ends s m
    exact ⟨scale,hp,preserved _ hm _ _ a,preserved _ hm _ _ w,preserved _ hm _ _ b,preserved _ hm _ _ c⟩

private theorem before_aux {i j : Reg} (hi : i.val<170) (hj : 170≤j.val) : i≠j := fun eq =>
  (hi.trans_le hj).ne (congrArg Fin.val eq)

theorem pick_exec (s : Mem) {d room v get address loc} (row : Mark s.heap d room v get address loc)
    (base : s.reg 171=.ptr row.record) (zero : s.reg 5=.nil) :
    ∃ t,pick.exec s=some t ∧ t.heap=s.heap ∧ t.reg 173=.ptr (loc (predecessorOf v get)) ∧
      ∀i : Reg,i.val<170 → t.reg i=s.reg i := by
  let a := s.put 172 (name (v.owner.map address))
  have readOwner : (load 171 1 172 : Code).exec s=some a := read_exec base row.owner
  have nzero : a.reg 5=.nil := zero
  have addr : a.reg 171=.ptr row.record := base
  cases own : v.owner with
  | none =>
    let t := a.put 173 (.ptr (loc v.p))
    have fetch : (load 171 2 173 : Code).exec a=some t := read_exec addr (row.direct own)
    have empty : a.reg 172=.nil := by simp [a,Store.put,name,own]
    refine ⟨t,by simp [pick,Script.exec,readOwner,Comparison.target,empty,nzero,fetch],rfl,by simp [t,Store.put,predecessorOf,own],?_⟩
    intro i little
    have h : i≠172 := before_aux little (by decide)
    have j : i≠173 := before_aux little (by decide)
    simp [t,a,Store.put,h,j]
  | some k =>
    let g := get k
    have owned : a.reg 172=.ptr (address k) := by simp [a,Store.put,name,own]
    obtain ⟨scale,pos,hi,den,first,last⟩ := row.ends k own
    let b := a.put 174 (.scalar v.p.1)
    let u := b.put 175 (.scalar (g.hi*scale))
    let w := u.put 176 (.scalar scale)
    let c := w.put 174 (.scalar (v.p.1*scale))
    have x : (load 171 0 174 : Code).exec a=some b := read_exec addr row.column
    have y : (load 172 1 175 : Code).exec b=some u := read_exec (show b.reg 172=.ptr (address k) from owned) hi
    have rd : (load 172 6 176 : Code).exec u=some w := read_exec (show u.reg 172=.ptr (address k) from owned) den
    have product : (assign (.arithmetic .mul 174 176 174) : Code).exec w=some c := by
      simp [c,w,u,b,assign,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,Arithmetic.eval]
    let t := c.put 173 (.ptr (loc (predecessorOf v get)))
    have ptr : c.reg 172=.ptr (address k) := owned
    have chosen : (Script.branch (.less 174 175) (load 172 2 173) (load 172 3 173) : Code).exec c=some t := by
      by_cases low : v.p.1<g.hi
      · have val : predecessorOf v get=facePoint k g.lo := by simp [predecessorOf,own,g,low]
        have get_ : (load 172 2 173 : Code).exec c=some t := by simpa only [t,val] using read_exec (d:=173) ptr first
        simpa [Script.exec,Comparison.target,c,w,u,b,Store.put,Function.update,low,mul_lt_mul_iff_left₀ pos] using get_
      · have val : predecessorOf v get=facePoint k g.hi := by simp [predecessorOf,own,g,low]
        have get_ : (load 172 3 173 : Code).exec c=some t := by simpa only [t,val] using read_exec (d:=173) ptr last
        simpa [Script.exec,Comparison.target,c,w,u,b,Store.put,Function.update,low,mul_lt_mul_iff_left₀ pos] using get_
    have test : (Comparison.equal 172 5).target a=some false := by simp [Comparison.target,owned,nzero]
    refine ⟨t,?_,rfl,rfl,?_⟩
    · simpa only [pick,Script.exec,readOwner,Option.bind_some,test,Bool.false_eq_true,↓reduceIte,x,y,rd,product] using chosen
    · intro i little
      have h : i≠172 := before_aux little (by decide)
      have j : i≠173 := before_aux little (by decide)
      have f : i≠174 := before_aux little (by decide)
      have g' : i≠175 := before_aux little (by decide)
      have n : i≠176 := before_aux little (by decide)
      simp [t,c,w,u,b,a,Store.put,h,j,f,g',n]

theorem run {T : Finset Point} {H guards} (d : Bool) (s : Mem) (v : MarkedVertex)
    (vert : v.p∈upperVertices T) (valid : v.Valid H)
    (sep : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T)))
    (index : CreateShortcuts.Extents T H guards) (get : Shortcut→CutGuard) (handles : ShortcutExtentRepair.Addressed guards get)
    (address : Shortcut→ℕ) (loc : Point→ℕ) (room : ℕ) (row : Mark s.heap d room v get address loc)
    (chain : Doubly s.heap ((UpperChain (discretize T H)).map loc)) (ptr : s.reg 49=.ptr room) (zero : s.reg 5=.nil) :
    ∃ (t : Mem) (cursor : Reestablish.Cursor (UpperChain (discretize T H)) v.p.1),
      ((lookup d).code 5).Runs s t 19 s.size ∧ t.heap=s.heap ∧
      t.reg 173=name (cursor.before.map loc).head? ∧ t.reg 174=name (cursor.after.map loc).head? ∧
      Links t.heap 1 (cursor.before.map loc) .nil ∧ Links t.heap 6 (cursor.after.map loc) .nil ∧
      ∀i : Reg,i.val<170 → t.reg i=s.reg i := by
  obtain ⟨cur,head⟩ := (predecessorOf_correct v vert valid sep index get handles).cursor
  let first := predecessorOf v get
  obtain ⟨xs,part⟩ := List.head?_eq_some_iff.mp head
  have repr : (UpperChain (discretize T H)).map loc=(xs.map loc).reverse++loc first::cur.after.map loc := by
    simpa only [part,List.reverse_cons,List.map_append,List.map_reverse,List.map_cons,List.map_nil,List.append_assoc,List.singleton_append] using congrArg (List.map loc) cur.repr
  have right := (links_append (xs.map loc).reverse _ _).mp (repr ▸ chain.forward)
  have succ : read s.heap (loc first) 6=some (name (cur.after.map loc).head?) := by
    simpa [nextAt,name] using right.2.1
  have rev : ((UpperChain (discretize T H)).map loc).reverse=(cur.after.map loc).reverse++(cur.before.map loc) := by
    simpa only [List.map_append,List.map_reverse,List.reverse_append,List.reverse_reverse] using congrArg (fun ys => (ys.map loc).reverse) cur.repr
  have prior := ((links_append _ _ .nil).mp (rev ▸ chain.backward)).2
  let a := (s.put 170 (.ptr row.book)).put 171 (.ptr row.record)
  have ld := read_exec (s:=s) (d:=170) ptr row.reference
  have ld' : (load 170 (sourceField d) 171 : Code).exec (s.put 170 (.ptr row.book))=some a := read_exec rfl row.entry
  obtain ⟨b,middle,heap,chosen,frame⟩ := pick_exec a row rfl zero
  let t := b.put 174 (name (cur.after.map loc).head?)
  have tail : (load 173 6 174 : Code).exec b=some t := read_exec chosen (heap ▸ succ)
  have ok : (lookup d).exec s=some t := by simp only [lookup,Script.exec,ld,Option.bind_some,ld',middle,tail]
  refine ⟨t,cur,((lookup d).sound 5 ok).1.mono ?_ le_rfl,heap,?_,rfl,heap ▸ prior,heap ▸ right.2.2,?_⟩
  · cases d <;> decide
  · simpa [t,Store.put,Function.update,part,name] using chosen
  · intro i little
    have h : i≠170 := before_aux little (by decide)
    have j : i≠171 := before_aux little (by decide)
    have f : i≠174 := before_aux little (by decide)
    simpa [t,a,Store.put,h,j,f] using frame i little

end DCH.Merger.Physical.PaperReplace.ClippedLookup
