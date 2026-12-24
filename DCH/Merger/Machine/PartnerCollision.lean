module

public import DCH.Merger.Machine.PartnerInstall
import Mathlib.Tactic

/-! When the new coordinate occurs on the opposite hull, attach it to
that occurrence's existing handle. This also covers a hidden handle and
distinct caller allocations for equal coordinates. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Register
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice
open scoped Classical

def joined (d : Bool) (m : Memory) (q y : Cell) (a : ℕ) : Memory :=
  {((loaded m (some y)).set 7 (.ptr a)) with heap:=changed m.heap a d (some q)}

theorem changed_read (h : Storage) (a : ℕ) (d : Bool) (q : Cell) (i : ℕ) (f : Fin 9)
    (handle : i≠a ∨ f≠side d) (shell : i≠q.addr ∨ f≠2) :
    FingerTree.Code.read (changed h a d (some q)) i f=FingerTree.Code.read h i f :=
  (read_set_other _ _ _ _ _ _ shell).trans (read_set_other _ _ _ _ _ _ handle)

theorem collision (d : Bool) (m : Memory) {dir a : ℕ} {q y : Cell} {flag : Word}
    (at_ : m.regs 0=.ptr q.addr) (found : FingerTree.Code.read m.heap q.addr 5=some (.ptr y.addr))
    (e : Entry m.heap d dir q.point y a flag) (data : HasPayload m.heap q) (sep : a≠q.addr) :
    let n := joined d m q y a
    (fragment d).Runs m n 7 m.heap.keys.card ∧ Installed n.heap d dir q (some y) a y.base flag ∧
    n.heap.keys=m.heap.keys ∧ n.regs 7=.ptr a ∧ n.regs 8=m.regs 8 ∧ n.regs 9=m.regs 9 := by
  let s := loaded m (some y)
  let t := s.set 7 (.ptr a)
  let h := setField m.heap a (side d) (.ptr q.addr)
  let k : Memory := {t with heap:=h}
  let n := joined d m q y a
  obtain ⟨_,la,_⟩ := fetch e.valid.primary
  obtain ⟨_,lq,_⟩ := fetch data.1
  have alive : a∈m.heap.keys := Finmap.mem_of_lookup_eq_some la
  have live : q.addr∈m.heap.keys := Finmap.mem_of_lookup_eq_some lq
  have start := enter d m (q:=q) (opt:=some y) at_ found
  have read_ := doRead (dst:=7) s (show s.regs 1=.ptr y.addr by simp [s,loaded,Memory.set,Function.update,ptr]) e.backlink
  have put := doWrite (src:=0) (field:=side d) t (show t.regs 7=.ptr a by simp [t,Memory.set]) alive
  have cur : t.regs 0=.ptr q.addr := by simpa [t,s,loaded,Memory.set,Function.update] using at_
  rw [cur] at put
  have patch : (Op.put ⟨7,side d,0⟩).apply t=some k := put
  have back := doWrite (dst:=0) (field:=2) (src:=7) k cur (show q.addr∈h.keys by simpa [h,set_keys] using live)
  rw [show k.regs 7=.ptr a by simp [k,t,Memory.set]] at back
  have last := block (blocks d) (b:=2) (dst:=3) (m:=s) (n:=n) (by
    change runOps s [.read 1 2 7,.put ⟨7,side d,0⟩,.put ⟨0,2,7⟩]=some n
    simp [runOps,read_,show s.set 7 (.ptr a)=t from rfl,patch,back]
    rfl) rfl
  have old_ : (owners (!d) y none).atSide (!d)=some y := by cases d <;> rfl
  have oldRows := e.valid.rows (!d) y old_
  have shell (f : Fin 9) (ne : f≠2) : FingerTree.Code.read n.heap a f=FingerTree.Code.read h a f :=
    read_set_other _ _ _ _ _ _ (.inr ne)
  have preserved (i : ℕ) (f : Fin 9) (atH : f≠side d) (atQ : i≠q.addr ∨ f≠2) :
      FingerTree.Code.read n.heap i f=FingerTree.Code.read m.heap i f := changed_read _ _ _ _ _ _ (.inr atH) atQ
  have field : Fields n.heap a y.base (owners d q (some y)) := by
    refine ⟨(preserved a 0 (by cases d <;> decide) (.inr (by decide))).trans e.valid.primary,fun b => ?_⟩
    rw [shell _ (by cases b <;> decide)]
    by_cases eq : b=d
    · subst b; rw [show (owners d q (some y)).atSide d=some q by cases d <;> rfl]
      simp [h,set_read alive,ptr]
    · have opp : b=(!d) := by cases b <;> cases d <;> simp_all
      subst b
      have unchanged := read_set_other m.heap a (side d) (.ptr q.addr) a (side (!d)) (.inr (by cases d <;> decide))
      exact unchanged.trans (by simpa only [old_,show (owners d q (some y)).atSide (!d)=some y by cases d <;> rfl] using e.valid.shell (!d))
  have both : HasRows m.heap q.point (owners d q (some y)) := by
    intro b v hv
    by_cases eq : b=d
    · subst b
      have id : q=v := by cases d <;> simpa [owners,Owners.atSide] using hv
      exact id ▸ ⟨rfl,data⟩
    · have id : y=v := by cases d <;> cases b <;> simp_all [owners,Owners.atSide]
      exact id ▸ oldRows
  have rows := hasRows_copy both (fun _ v _ => preserved v.addr 0 (by cases d <;> decide) (.inr (by decide)))
    (fun _ v _ f hf => preserved v.base f (by rcases hf with rfl|rfl <;> cases d <;> decide) (.inr (by rcases hf with rfl|rfl <;> decide)))
  have backlinkQ : FingerTree.Code.read n.heap q.addr 2=some (.ptr a) := by
    apply backlink_hit
    simpa [set_keys] using live
  have backlinkY : FingerTree.Code.read n.heap y.addr 2=some (.ptr a) := by
    by_cases eq : y.addr=q.addr
    · simpa [eq] using backlinkQ
    · exact (preserved y.addr 2 (by cases d <;> decide) (.inl eq)).trans e.backlink
  have occurrence : (owners d q (some y)).atSide (!d)=some y := by cases d <;> rfl
  refine ⟨?_,⟨⟨field,⟨!d,y,occurrence,rfl⟩,rows⟩,?_,
    (preserved a 8 (by cases d <;> decide) (.inr (by decide))).trans e.parent,
    (preserved a 2 (by cases d <;> decide) (.inl sep)).trans e.marked,fun h => nomatch h⟩,?_,?_,?_,?_⟩
  · change Trace (machine (blocks d)) (state _ (entry _ 0) m) (state _ (entry _ 3) n) 7 m.heap.keys.card
    simpa [blocks,Op.allocations,s,loaded,Memory.set] using start.then_ last
  · intro b v hv
    cases d <;> cases b <;> simp [owners,Owners.atSide] at hv <;> subst v <;> assumption
  · simp [joined,changed,backlink_keys,set_keys]
  · simp [joined,Memory.set]
  · simp [joined,loaded,Memory.set,Function.update]
  · simp [joined,loaded,Memory.set,Function.update]

end DCH.Merger.Physical.SharedHandle.Register
