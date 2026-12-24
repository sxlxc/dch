module

public import DCH.JoinDelete.PacketCopy
import Mathlib.Tactic

/-! Growing the per-point stack of permanent level occurrences. The top
word lives on the stable caller base. A new upper occurrence links to the
previous top and becomes its upward continuation. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.LocatorStack
open PointerMachine FingerTree.Code Merger.Physical Merger.Physical.BridgeCode SourceSplice
open ExtractorMove (Local)
open scoped Classical
abbrev Code := Script 10 9

/-- The two directions are actual record threads, from the base to its
highest occurrence and from the lowest occurrence to the highest. -/
structure Stack (h : Storage) (base : ℕ) (slots : List ℕ) : Prop where
  down : Links h 5 (base::slots) .nil
  up : Links h 4 slots.reverse .nil
  bases : ∀ a∈slots,FingerTree.Code.read h a 0=some (.ptr base)
  unique : (base::slots).Nodup

def readTop : Code := ops [.read 0 0 1,.read 1 5 2,.assignment (.clear 3)]
def setLinks : Code := ops [.write 0 4 3,.write 0 5 2,.write 1 5 0]
def previous : Code := .branch (.equal 2 3) .skip (.atom (.write 2 4 0))
def push : Code := .seq readTop (.seq setLinks previous)

private def patch (h : Storage) (a b : ℕ) (old : Word) :=
  setField (setField (setField h a 4 .nil) a 5 old) b 5 (.ptr a)

private theorem write_exec (s : Local) (p v : Fin 10) (i : ℕ) (f : Fin 9) (w : Word)
    (pos : s.reg p=.ptr i) (val : s.reg v=w) (exist_ : i∈s.heap.keys) :
    (Atom.write p f v).exec s=some ⟨s.reg,setField s.heap i f w⟩ := by
  obtain ⟨r,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp exist_))
  simp [Atom.exec,pos,val,lk,setField]

private theorem patch_exec (m : Local) (a b : ℕ) (old : Word) (atSlot : m.reg 0=.ptr a)
    (base : FingerTree.Code.read m.heap a 0=some (.ptr b)) (top : FingerTree.Code.read m.heap b 5=some old) :
    let z := (((m.put 1 (.ptr b)).put 2 old).put 3 .nil)
    let w : Local := ⟨z.reg,patch m.heap a b old⟩
    readTop.exec m=some z ∧ setLinks.exec z=some w := by
  obtain ⟨row,lk,pt⟩ := fetch base
  obtain ⟨br,bl,t⟩ := fetch top
  let z := ((m.put 1 (.ptr b)).put 2 old).put 3 .nil
  have aL : a∈m.heap.keys := Finmap.mem_of_lookup_eq_some lk
  have bL : b∈m.heap.keys := Finmap.mem_of_lookup_eq_some bl
  let x : Local := ⟨z.reg,setField m.heap a 4 .nil⟩
  let y : Local := ⟨z.reg,setField x.heap a 5 old⟩
  have one := write_exec z 0 3 a 4 .nil atSlot (by simp [z,Store.put]) aL
  have two := write_exec x 0 2 a 5 old atSlot (by simp [x,z,Store.put,Function.update]) (by simpa [x,set_keys] using aL)
  have three := write_exec y 1 0 b 5 (.ptr a) (by simp [y,z,Store.put,Function.update]) atSlot
    (by simpa [y,x,set_keys] using bL)
  change (Atom.write 0 4 3).exec z=some x at one
  change (Atom.write 0 5 2).exec x=some y at two
  refine ⟨by simp [readTop,ops,Script.exec,Atom.exec,Assignment.eval,atSlot,lk,pt,bl,t,Store.put,Function.update],?_⟩
  change setLinks.exec z = _
  simp only [setLinks,ops,Script.exec,one,Option.bind_some,two,three]
  rfl

private theorem patch_read {h : Storage} {a b : ℕ} {w : Word} (aL : a∈h.keys) (bL : b∈h.keys) (x : ℕ) (f : Fin 9) :
    FingerTree.Code.read (patch h a b w) x f=
    if x=b ∧ f=5 then some (.ptr a) else if x=a ∧ f=5 then some w else if x=a ∧ f=4 then some .nil
    else FingerTree.Code.read h x f := by
  simp [patch,set_read (by simpa [set_keys] using bL : b∈(setField (setField h a 4 .nil) a 5 w).keys),
    set_read (by simpa [set_keys] using aL : a∈(setField h a 4 .nil).keys),set_read aL]

/-- Push a freshly exposed occurrence. The shell already belongs to the
caller. This operation makes it the new top without allocating, and it
preserves the shell's merger handle and horizontal links. -/
theorem push_runs (m : Local) (b a : ℕ) (slots : List ℕ) (stack : Stack m.heap b slots)
    (fresh : a∉b::slots) (pos : m.reg 0=.ptr a) (base : FingerTree.Code.read m.heap a 0=some (.ptr b)) :
    ∃ n, (push.code 0).Runs m n push.cost m.size ∧ Stack n.heap b (a::slots) ∧ n.heap.keys=m.heap.keys ∧
      (∀ i f,f≠4 → f≠5 → FingerTree.Code.read n.heap i f=FingerTree.Code.read m.heap i f) ∧
      (∀ i,i≠a → i≠b → i∉slots.head? → ∀ f,FingerTree.Code.read n.heap i f=FingerTree.Code.read m.heap i f) ∧
      (∀ j : Fin 10,4≤j.val → n.reg j=m.reg j) := by
  let old := nextAt slots .nil
  let z := ((m.put 1 (.ptr b)).put 2 old).put 3 .nil
  let w : Local := ⟨z.reg,patch m.heap a b old⟩
  have top := stack.down.1
  have bs := fetch top
  obtain ⟨_,bl,_⟩ := bs
  obtain ⟨_,al,_⟩ := fetch base
  have aL : a∈m.heap.keys := Finmap.mem_of_lookup_eq_some al
  have bL : b∈m.heap.keys := Finmap.mem_of_lookup_eq_some bl
  obtain ⟨init,work⟩ := patch_exec m a b old pos base top
  change readTop.exec m=some z at init
  change setLinks.exec z=some w at work
  have keys : w.heap.keys=m.heap.keys := by simp [w,patch,set_keys]
  have ab : a≠b := fun e => fresh (e ▸ List.mem_cons_self)
  have outside : a∉slots := fun mem => fresh (.tail _ mem)
  have finish_ (n : Local) (last : previous.exec w=some n) (kn : n.heap.keys=m.heap.keys)
      (effect : ∀ x f,FingerTree.Code.read n.heap x f=
        if x∈slots.head? ∧ f=4 then some (.ptr a) else FingerTree.Code.read w.heap x f) :
      (∀ j : Fin 10,4≤j.val → n.reg j=m.reg j) →
      ∃ n, (push.code 0).Runs m n push.cost m.size ∧ Stack n.heap b (a::slots) ∧ n.heap.keys=m.heap.keys ∧
        (∀ i f,f≠4 → f≠5 → FingerTree.Code.read n.heap i f=FingerTree.Code.read m.heap i f) ∧
        (∀ i,i≠a → i≠b → i∉slots.head? → ∀ f,FingerTree.Code.read n.heap i f=FingerTree.Code.read m.heap i f) ∧
      (∀ j : Fin 10,4≤j.val → n.reg j=m.reg j) := by
    intro regs
    have eval_ : push.exec m=some n := by simp [push,Script.exec,init,work,last]
    have val (x f) := (effect x f).trans (by rw [show w.heap=patch m.heap a b old from rfl,patch_read aL bL])
    have nohead : a∉slots.head? := fun e => outside (List.mem_of_mem_head? e)
    have framed (i f) (four : f≠4) (five : f≠5) : FingerTree.Code.read n.heap i f=FingerTree.Code.read m.heap i f := by
      simp [val,four,five]
    refine ⟨n,(push.sound 0 eval_).1,⟨?_,?_,?_,?_⟩,kn,framed,?_,regs⟩
    · change _ ∧ _ ∧ Links n.heap 5 slots .nil
      refine ⟨by simp [val,nextAt],by simp [val,ab,old],stack.down.2.copy (fun x hx => ?_)⟩
      have ne : x≠a := fun e => outside (e ▸ hx)
      have nb : x≠b := fun e => (List.nodup_cons.mp stack.unique).1 (e ▸ hx)
      simp [val,ne,nb]
    · rw [List.reverse_cons,links_append]
      refine ⟨links_change_tail stack.up (List.nodup_reverse.mpr (List.nodup_cons.mp stack.unique).2) ?_ ?_,?_⟩
      · intro x hx away
        have ne : x≠a := fun e => outside (e ▸ List.mem_reverse.mp hx)
        have skip : x∉slots.head? := by simpa using away
        simp [val,skip,ne]
      · intro x hx
        have head_ : x∈slots.head? := by simpa using hx
        simp [val,head_,nextAt]
      · exact ⟨by simp [val,nohead,nextAt],trivial⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|h
      · exact (framed _ _ (by decide) (by decide)).trans base
      · exact (framed _ _ (by decide) (by decide)).trans (stack.bases _ h)
    · exact List.nodup_cons.mpr ⟨by simp [ab.symm,(List.nodup_cons.mp stack.unique).1],
        List.nodup_cons.mpr ⟨outside,(List.nodup_cons.mp stack.unique).2⟩⟩
    · intro i na nb nh f;simp [val,na,nb,nh]
  cases eq : slots.head? with
  | none =>
    rw [←eq]
    have end_ : old=.nil := by simp [old,nextAt,eq]
    exact finish_ w (by simp [previous,Script.exec,Comparison.target,w,z,Store.put,Function.update,end_]) keys (by simp [eq]) (fun j hj => by fin_cases j <;> simp_all [w,z,Store.put,Function.update])
  | some x =>
    rw [←eq]
    have end_ : old=.ptr x := by simp [old,nextAt,eq]
    have was := fetch (stack.bases x (List.mem_of_mem_head? eq))
    obtain ⟨_,lk,_⟩ := was
    let n : Local := ⟨w.reg,setField w.heap x 4 (.ptr a)⟩
    have live : x∈w.heap.keys := keys ▸ Finmap.mem_of_lookup_eq_some lk
    have put := write_exec w 2 0 x 4 (.ptr a) (by simp [w,z,Store.put,Function.update,end_]) pos live
    refine finish_ n (by simp [previous,Script.exec,Comparison.target,show w.reg 2=.ptr x from end_,
      show w.reg 3=.nil from rfl,put,n]) ((set_keys ..).trans keys) ?_ (fun j hj => by fin_cases j <;> simp_all [n,w,z,Store.put,Function.update])
    intro i f;simp [n,set_read live,eq,eq_comm]

end DCH.JoinDelete.Physical.LocatorStack
