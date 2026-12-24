module

public import DCH.Perturb.Machine.KeyRecords
public import DCH.Parametric.PageEditMachine
import Mathlib.Tactic

/-! Historical-key comparison directly on the hierarchy's four-field heap.
The finite predicate program dispatches from the stored constructor tags.
Its two root addresses suffice even at coincident unperturbed crossings. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.PageKeyMachine
open PointerMachine Perturb Perturb.Sparse.Physical.Template Workspace
open RecordKeys.Physical Merger.Physical.BridgeCode
open BTree.Addressed.DirectoryMachine (row)
open FingerTree.ReadCode.Block (Heap)
open scoped Classical

def PointAt (h : Heap 4) (i : ℕ) (x : Row) := ∃ r,h.lookup i=some r ∧
  r 0=.scalar x.point.1 ∧ r 1=.scalar x.point.2 ∧ r 2=.scalar x.exponent

def KeyAt (h : Heap 4) (fb : Row) (i : ℕ) (k : Key) := ∃ l r,
  h.lookup i=some (row (.scalar (Entry.tag k).val) (.ptr l) (.ptr r) .nil) ∧
  PointAt h l (ends fb k).1 ∧ PointAt h r (ends fb k).2

def CutAt (h : Heap 4) (fb : Row) (i : ℕ) (c : Cut) := ∃ l r aux,
  h.lookup i=some (row (.scalar (Entry.cutTag c).val) (.ptr l) (.ptr r) aux) ∧
  KeyAt h fb l (first c) ∧ KeyAt h fb r (second c)

theorem CutAt.mono {h k : Heap 4} {fb i c} (v : CutAt h fb i c) (keep : PageEditMachine.Kept h k) :
    CutAt k fb i c := by
  have pt {j x} (ok : PointAt h j x) : PointAt k j x := by
    obtain ⟨r,rd,rest⟩ := ok;exact ⟨r,keep _ _ rd,rest⟩
  have leaf {j z} (ok : KeyAt h fb j z) : KeyAt k fb j z := by
    obtain ⟨a,b,rd,x,y⟩ := ok;exact ⟨a,b,keep _ _ rd,pt x,pt y⟩
  obtain ⟨a,b,aux,rd,x,y⟩ := v
  exact ⟨a,b,aux,keep _ _ rd,leaf x,leaf y⟩

abbrev Path := Binding 2 4
def side : Fin 4→Fin 2 := ![0,0,1,1]
def child : Fin 4→Fin 4 := ![1,2,1,2]
def leaf (i : Fin 4) : Path := .field (.arg (side i)) (child i)
def endpoint : Fin 8→Path := Fin.addCases (m:=4) (n:=4) (motive:=fun _ => Path)
  (fun i => .field (leaf i) 1) (fun i => .field (leaf i) 2)
def tags : Fin 6→Path := Fin.addCases (m:=4) (n:=2) (motive:=fun _ => Path)
  (fun i => .field (leaf i) 0) (fun i => .field (.arg i) 0)
def paths : Fin (arity 8)→Path := Fin.addCases (fun i => .field (endpoint i) 0)
  (Fin.addCases (fun i => .field (endpoint i) 1) (Fin.addCases (fun i => .field (endpoint i) 2) (fun _ => .const 0)))

abbrev Width := Entry.bank+(2+8)
abbrev Native := Entry.Mem 2 4
def cmp := Entry.routine tags (fun _ => paths)
def clock := Entry.clock tags (fun _ => paths)

theorem ready (s : Native) (a b : Cut) (fb : Row) {u v}
    (left : CutAt s.heap fb u a) (right : CutAt s.heap fb v b)
    (lp : external s 0=.ptr u) (rp : external s 1=.ptr v) :
    (∀ i,(tags i).value (external s) s.heap=some (.scalar (Entry.mode a b i).val)) ∧
    ∀ i,(paths i).value (external s) s.heap=some (.scalar ((operands a b fb).values i)) := by
  obtain ⟨l,r,aux₁,al,lk₁,lk₂⟩ := left
  obtain ⟨c,d,aux₂,bl,rk₁,rk₂⟩ := right
  let ks : Fin 4→ℕ := ![l,r,c,d]
  have atKey (i : Fin 4) : KeyAt s.heap fb (ks i) (leaves a b i) := by
    fin_cases i <;> assumption
  have heads (i : Fin 4) : (leaf i).value (external s) s.heap=some (.ptr (ks i)) := by
    fin_cases i <;> simp [leaf,side,child,Binding.value,lp,rp,al,bl,ks,row]
  have inp (i : Fin 4) : ∃ x y,
      ((leaf i).field 0).value (external s) s.heap=some (.scalar (Entry.tag (leaves a b i)).val) ∧
      ((leaf i).field 1).value (external s) s.heap=some (.ptr x) ∧
      ((leaf i).field 2).value (external s) s.heap=some (.ptr y) ∧
      PointAt s.heap x (ends fb (leaves a b i)).1 ∧ PointAt s.heap y (ends fb (leaves a b i)).2 := by
    obtain ⟨x,y,read,hx,hy⟩ := atKey i
    exact ⟨x,y,by simp [Binding.value,heads,read,row],by simp [Binding.value,heads,read,row],
      by simp [Binding.value,heads,read,row],hx,hy⟩
  have rows (i : Fin 8) : ∃ x,(endpoint i).value (external s) s.heap=some (.ptr x) ∧
      PointAt s.heap x (Physical.endpoints a b fb i) := by
    refine Fin.addCases (m:=4) (n:=4) (motive:=fun j => ∃ x,(endpoint j).value (external s) s.heap=some (.ptr x) ∧
      PointAt s.heap x (Physical.endpoints a b fb j)) (fun j => ?_) (fun j => ?_) i
    · obtain ⟨x,y,_,lk,_,px,_⟩ := inp j
      exact ⟨x,by simpa only [endpoint,Fin.addCases_left] using lk,by simpa only [Physical.endpoints,Fin.addCases_left] using px⟩
    · obtain ⟨x,y,_,_,lk,_,py⟩ := inp j
      exact ⟨y,by simpa only [endpoint,Fin.addCases_right] using lk,by simpa only [Physical.endpoints,Fin.addCases_right] using py⟩
  constructor
  · intro i
    refine Fin.addCases (m:=4) (n:=2) (motive:=fun j => (tags j).value (external s) s.heap=some (.scalar (Entry.mode a b j).val))
      (fun j => ?_) (fun j => ?_) i
    · obtain ⟨_,_,p,_⟩ := inp j;simpa only [tags,Entry.mode,Fin.addCases_left] using p
    · simp only [tags,Entry.mode,Fin.addCases_right]
      fin_cases j <;> simp [Binding.value,lp,rp,al,bl,row]
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · obtain ⟨_,read,_,lk,x,_,_⟩ := rows j
      simp [paths,Binding.value,read,lk,x,Operands.values,operands]
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · obtain ⟨_,read,_,lk,_,y,_⟩ := rows k
        simp [paths,Binding.value,read,lk,y,Operands.values,operands]
      · refine Fin.addCases (fun n => ?_) (fun n => ?_) k
        · obtain ⟨_,read,_,lk,_,_,p⟩ := rows n
          simp [paths,Binding.value,read,lk,p,Operands.values,operands]
        · simp only [paths,Operands.values,operands,Fin.addCases_right,Binding.value]

theorem native_runs (s : Native) (a b : Cut) (fb : Row) (tag : Point→ℕ)
    (fallback : fb.Valid tag) (va : ∀r∈a.origin,r.Valid tag) (vb : ∀r∈b.origin,r.Valid tag)
    {u v} (left : CutAt s.heap fb u a) (right : CutAt s.heap fb v b)
    (lp : external s 0=.ptr u) (rp : external s 1=.ptr v) :
    ∃ t,cmp.Runs s t clock s.size ∧ t.heap=s.heap ∧
      t.reg (Entry.work 2 1)=.scalar (Perturb.Sparse.Physical.encode (test a b).ret) := by
  obtain ⟨mode,scalars⟩ := ready s a b fb left right lp rp
  obtain ⟨t,tr,he,_,order⟩ := Entry.comparator tags (fun _ => paths) a b fb tag fallback va vb s mode scalars
  exact ⟨t,tr,he,(evaluate_cost a b).1 ▸ order⟩

abbrev Mem := PointerMachine.Store (Width+32) 4
abbrev Code := Script (Width+32) 4
def port (i : Fin 32) : Fin (Width+32) := Fin.natAdd Width i
def inner (i : Fin Width) : Fin (Width+32) := Fin.castAdd 32 i

theorem apart (i : Fin 32) (j : Fin Width) : port i≠inner j := by
  intro h;have a := congrArg Fin.val h;change Width+i.val=j.val at a;omega

def input : Code := ops [.assignment (.copy (port 0) (inner (Entry.src 0))),
  .assignment (.copy (port 1) (inner (Entry.src 1)))]
def result : Code := assign (.copy (inner (Entry.work 2 1)) (port 2))
def program : Routine (Width+32) 4 := .seq (port 0) (input.code (port 0)) (.seq (port 0) (cmp.bank 32) (result.code (port 0)))

/-- Ports 0 and 1 name the two comparison records. Port 2 receives
minus one, zero or one, and the caller's other ports survive the call. -/
theorem compare_runs (s : Mem) (a b : Cut) (fb : Row) (tag : Point→ℕ)
    (fallback : fb.Valid tag) (va : ∀r∈a.origin,r.Valid tag) (vb : ∀r∈b.origin,r.Valid tag)
    {u v} (left : CutAt s.heap fb u a) (right : CutAt s.heap fb v b)
    (lp : s.reg (port 0)=.ptr u) (rp : s.reg (port 1)=.ptr v) :
    ∃ t,program.Runs s t (clock+7) s.size ∧ t.heap=s.heap ∧
      t.reg (port 2)=.scalar (Perturb.Sparse.Physical.encode (test a b).ret) ∧
      ∀ j : Fin 32,j≠2 → t.reg (port j)=s.reg (port j) := by
  let m := (s.put (inner (Entry.src 0)) (.ptr u)).put (inner (Entry.src 1)) (.ptr v)
  have ev : input.exec s=some m := by
    simp [input,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update_of_ne (apart 1 _),lp,rp,m]
  have ne : inner (Entry.src 0)≠inner (Entry.src 1) := by
    intro eq;have e := congrArg Fin.val eq;change Entry.bank+0=Entry.bank+1 at e;omega
  have ml : external m.base 0=.ptr u := by
    change m.reg (inner (Entry.src 0))=.ptr u;simp [m,Store.put,Function.update_of_ne ne]
  have mr : external m.base 1=.ptr v := by change m.reg (inner (Entry.src 1))=.ptr v;simp [m,Store.put]
  obtain ⟨w,tr,wh,val⟩ := native_runs m.base a b fb tag fallback va vb left right ml mr
  let z := w.extend m.extra
  have banked := cmp.bank_runs m.extra tr
  rw [Store.extend_base] at banked
  let ans := Word.scalar (Perturb.Sparse.Physical.encode (test a b).ret)
  let t := z.put (port 2) ans
  have atAns : z.reg (inner (Entry.work 2 1))=ans := by simpa [z,inner,Store.extend] using val
  have cp : result.exec z=some t := by simp [result,assign,Script.exec,Atom.exec,Assignment.eval,atAns,t]
  have size : z.size=s.size := congrArg (fun h => h.keys.card) wh
  have ic : input.cost=4 := rfl
  have oc : result.cost=1 := rfl
  refine ⟨t,(Routine.seq_runs _ (input.sound _ ev).1 (Routine.seq_runs _ banked (result.sound _ cp).1)).mono
    (by rw [ic,oc];omega) (by change max s.size (max s.size z.size)≤_;omega),
    wh,Function.update_self ..,?_⟩
  intro j away
  have ne₂ : port j≠port 2 := fun eq => away ((Fin.natAddEmb Width).injective eq)
  change Function.update z.reg (port 2) ans (port j)=_
  rw [Function.update_of_ne ne₂]
  have old : z.reg (port j)=m.reg (port j) := by simp [z,port,Store.extend,Store.extra]
  rw [old];change Function.update (Function.update s.reg _ _) _ _ (port j)=_
  rw [Function.update_of_ne (apart j _),Function.update_of_ne (apart j _)]

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.PageKeyMachine
