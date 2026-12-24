module

public import DCH.Merger.Machine.RetireHandle
import Mathlib.Tactic

/-! Complete both retirement branches. The heap size decreases by three
for a sole owner, by two for two independent caller bases, and by one
when the opposite occurrence shares the caller base. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Retire
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice Register
open scoped Classical

theorem base_away {h : Storage} {a b : ℕ} {q : Cell} {o : Owners} (fields : Fields h a b o) (data : Base h q) : q.base≠a := by
  obtain ⟨r,lk,x,_⟩ := data
  intro eq
  have here := fields.primary
  rw [←eq] at here
  simp [FingerTree.Code.read,lk,x] at here

theorem run (d : Bool) (m : Memory) (a : ℕ) (old : Cell) (other : Option Cell) (base : ℕ)
    (arg : m.regs 0=.ptr a) (fields : Fields m.heap a base (owners d old other)) (row : HasPayload m.heap old)
    (apart : a≠old.addr) (opposite : ∀ y, other=some y → HasPayload m.heap y ∧ y.addr≠old.addr) :
    ∃ n, (fragment d).Runs m n 12 m.heap.keys.card ∧ n.heap=kept m.heap d a old other ∧
      n.heap.keys.card+spent old other=m.heap.keys.card ∧ n.regs 0=m.regs 0 ∧ n.regs 9=m.regs 9 ∧ n.regs 7=ptr (other.map Cell.base) := by
  let s := detach d m a old other
  have initial := start d m a old other base arg fields row
  obtain ⟨_,lk,_⟩ := fetch row.1
  obtain ⟨_,bv,_,_⟩ := row.2
  obtain ⟨_,la,_⟩ := fetch fields.primary
  have x : old.addr∈m.heap.keys := Finmap.mem_of_lookup_eq_some lk
  have b : old.base∈m.heap.keys := Finmap.mem_of_lookup_eq_some bv
  have t : a∈m.heap.keys := Finmap.mem_of_lookup_eq_some la
  have notBase := base_away fields row.2
  have notShell := base_not_shell row.2 row
  have ks : s.heap.keys=m.heap.keys.erase old.addr := by simp [s,detach,clearSide,set_keys]
  have cap : s.heap.keys.card+1=m.heap.keys.card := by rw [ks]; exact Finset.card_erase_add_one x
  have lb : old.base∈s.heap.keys := ks ▸ Finset.mem_erase.mpr ⟨notShell,b⟩
  have lh : a∈s.heap.keys := ks ▸ Finset.mem_erase.mpr ⟨apart,t⟩
  have s0 : s.regs 0=.ptr a := by simp [s,detach,Function.update,arg]
  have s8 : s.regs 8=.ptr old.base := by simp [s,detach,Function.update]
  cases other with
  | none =>
    let k : Memory := {s with heap:=s.heap.erase old.base}
    let n : Memory := {k with heap:=k.heap.erase a}
    have baseDel := release s s8 lb
    have handleDel := release (i:=0) k s0 (show a∈k.heap.keys by simp only [k,Finmap.keys_erase];exact Finset.mem_erase.mpr ⟨notBase.symm,lh⟩)
    have body := block (blocks d) (b:=1) (dst:=4) (m:=s) (n:=n) (by
      change runOps s [.release 8,.release 0]=some n
      have t1 : (Op.release 8).apply s=some k := baseDel
      simp [runOps,t1,handleDel,n]) rfl
    have size1 := Finset.card_erase_add_one lb
    have size2 := Finset.card_erase_add_one (show a∈s.heap.keys.erase old.base from Finset.mem_erase.mpr ⟨notBase.symm,lh⟩)
    refine ⟨n,?_,rfl,?_,?_,?_,?_⟩
    · exact (initial.then_ body).weaken (by simp [blocks]) (by simp [blocks,Op.allocations];omega)
    · simp only [n,k,Finmap.keys_erase,spent];omega
    · simp [n,k,s,detach,Function.update]
    · simp [n,k,s,detach,Function.update]
    · simp [n,k,s,detach,Function.update,ptr]
  | some y =>
    obtain ⟨opp,sep⟩ := opposite y rfl
    have r7 : s.regs 7=.ptr y.addr := by simp [s,detach,ptr]
    have source : FingerTree.Code.read s.heap y.addr 0=some (.ptr y.base) := by
      change FingerTree.Code.read ((setField m.heap a (side d) .nil).erase old.addr) y.addr 0=_
      have preserve := (read_set_other m.heap a (side d) .nil y.addr 0 (.inr (by cases d <;> decide))).trans opp.1
      simpa [FingerTree.Code.read,Finmap.lookup_erase_ne sep] using preserve
    let u := s.set 7 (.ptr y.base)
    let k : Memory := {u with heap:=setField s.heap a 0 (.ptr y.base)}
    have read_ := doRead (dst:=7) s r7 source
    have patch := doWrite (src:=7) (field:=0) (dst:=0) u (show u.regs 0=.ptr a by simpa [u,Memory.set,Function.update] using s0) lh
    rw [show u.regs 7=.ptr y.base by simp [u,Memory.set]] at patch
    have route (b' : Fin 5) (j : Jump.target ((blocks d) 2).jump k=some b') :=
      block (blocks d) (b:=2) (dst:=b') (m:=s) (n:=k) (by
        change runOps s [.read 7 0 7,.put ⟨0,0,7⟩]=_
        have put : (Op.put ⟨0,0,7⟩).apply u=some k := patch
        simp [runOps,read_,show s.set 7 (.ptr y.base)=u from rfl,put]) j
    have kk : k.heap.keys=s.heap.keys := set_keys ..
    by_cases eq : old.base=y.base
    · have finish := route 4 (by simp [blocks,Jump.target,k,u,Memory.set,Function.update,s8,eq])
      refine ⟨k,(initial.then_ finish).weaken (by simp [blocks]) (by simp [blocks,Op.allocations];omega),
        by simp [k,s,detach,kept,eq],by simpa [spent,eq,kk] using cap,?_,?_,?_⟩ <;> simp [k,u,s,detach,Memory.set,Function.update,ptr]
    · have finish := route 3 (by simp [blocks,Jump.target,k,u,Memory.set,Function.update,s8,eq])
      let n : Memory := {k with heap:=k.heap.erase old.base}
      have del_ := release k (show k.regs 8=.ptr old.base by simpa [k,u,Memory.set,Function.update] using s8) (kk ▸ lb)
      have last := block (blocks d) (b:=3) (dst:=4) (m:=k) (n:=n) (by simp [blocks,runOps,del_,n]) rfl
      have rem := Finset.card_erase_add_one (show old.base∈k.heap.keys from kk ▸ lb)
      refine ⟨n,((initial.then_ finish).then_ last).weaken (by simp [blocks]) (by simp [blocks,Op.allocations,kk];omega),
        by simp [n,k,s,detach,kept,eq],?_,?_,?_,?_⟩
      · simp only [n,Finmap.keys_erase,spent,ite_eq_right_iff.mpr (fun yes => False.elim (eq yes))];rw [kk] at rem ⊢;omega
      · simp [n,k,u,s,detach,Memory.set,Function.update]
      · simp [n,k,u,s,detach,Memory.set,Function.update]
      · simp [n,k,u,Memory.set,ptr]

end DCH.Merger.Physical.SharedHandle.Retire
