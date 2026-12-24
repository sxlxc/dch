module

public import DCH.Merger.Machine.PublicSplice
import Mathlib.Tactic

/-! Retire a removed occurrence and its base when no active source
retains it. Erasure happens before output allocation on the empty-side
branch, so both the retained and the peak heap sizes are explicit. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SourceSplice
open PointerMachine FingerTree.Code FingerTree.Code.Flow

theorem Links.erase {h : Storage} {f xs w} (s : Links h f xs w) {a : ℕ} (no : a∉xs) :
    Links (h.erase a) f xs w := by
  apply s.copy
  intro i hi
  have ne : i≠a := fun eq => no (eq ▸ hi)
  simp [FingerTree.Code.read,Finmap.lookup_erase_ne ne]

theorem HasPayload.erase {h : Storage} {q : Cell} (s : HasPayload h q) {a : ℕ} (shell : q.addr≠a) (base : q.base≠a) :
    HasPayload (h.erase a) q := by
  obtain ⟨own,r,lk,x,y⟩ := s
  exact ⟨by simpa [FingerTree.Code.read,Finmap.lookup_erase_ne shell] using own,
    _,by simpa [Finmap.lookup_erase_ne base] using lk,x,y⟩

theorem Thread.erase {h : Storage} {root : ℕ} {xs : List Cell} (s : Thread h root xs) (a : ℕ)
    (header : root≠a) (shells : ∀ q∈xs, q.addr≠a) (bases : ∀ q∈xs, q.base≠a) : Thread (h.erase a) root xs := by
  have no : a∉xs.map Cell.addr := by simpa only [List.mem_map,not_exists,not_and] using shells
  have f := s.forward.erase (a:=a) (fun h => (List.mem_cons.mp h).elim header.symm no)
  exact ⟨f,s.backward.erase (by simpa [header.symm] using no),s.unique,
    build_chain _ f.2 (fun q h => (Chain.hasPayload s.cells h).erase (shells q h) (bases q h))⟩

theorem base_same {h : Storage} {q z : Cell} (s : Base h q) (t : Base h z) (eq : q.base=z.base) : q.point=z.point := by
  obtain ⟨r,lk,x,y⟩ := s
  obtain ⟨r',lk',x',y'⟩ := t
  rw [eq,lk'] at lk
  obtain rfl := Option.some.inj lk
  exact Prod.ext (Word.scalar.inj (x.symm.trans x')) (Word.scalar.inj (y.symm.trans y'))

theorem shell_same {h : Storage} {q z : Cell} (s : HasPayload h q) (t : HasPayload h z) (eq : q.addr=z.addr) : q.point=z.point := by
  have id := s.1
  rw [eq,t.1] at id
  exact base_same s.2 t.2 (Word.ptr.inj (Option.some.inj id).symm)

def retired (h : Storage) (old : Cell) := (h.erase old.base).erase old.addr

theorem Thread.retire {h : Storage} {root old xs} (s : Thread h root xs) (own : HasPayload h old)
    (rootOld : root≠old.addr) (gone : old.point∉xs.map Cell.point) : Thread (retired h old) root xs := by
  have per (q : Cell) (hq : q∈xs) := Chain.hasPayload s.cells hq
  have points (q : Cell) (hq : q∈xs) : q.point≠old.point := fun eq => gone (eq ▸ List.mem_map_of_mem (f:=Cell.point) hq)
  apply Thread.erase (s.erase old.base (base_not_header own.2 s).symm
    (fun q hq => (base_not_shell own.2 (per q hq)).symm)
    (fun q hq eq => points q hq (base_same (per q hq).2 own.2 eq))) old.addr rootOld
  · exact fun q hq eq => points q hq (shell_same (per q hq) own eq)
  · exact fun q hq => base_not_shell (per q hq).2 own

theorem retired_size {h : Storage} {old : Cell} (alive : HasPayload h old) :
    (retired h old).keys.card+2=h.keys.card := by
  obtain ⟨_,lk,_⟩ := fetch alive.1
  obtain ⟨_,base,_,_⟩ := alive.2
  have shellMem : old.addr∈h.keys := Finmap.mem_of_lookup_eq_some lk
  have baseMem : old.base∈h.keys := Finmap.mem_of_lookup_eq_some base
  have ne := base_not_shell alive.2 alive
  have a := Finset.card_erase_add_one baseMem
  have b := Finset.card_erase_add_one (show old.addr∈h.keys.erase old.base from Finset.mem_erase.mpr ⟨ne.symm,shellMem⟩)
  simp only [retired,Finmap.keys_erase]
  omega

def retireCode (b : Fin 2) : Block (Fin 2) :=
  if b=0 then ⟨[.read 6 0 8,.release 8,.release 6,.copy 1 0,.clear 2],.go 1⟩ else ⟨[],.stop⟩

def afterRetire (m : Memory) (old : Cell) : Memory :=
  ⟨Function.update (Function.update (Function.update m.regs 8 (.ptr old.base)) 0 (m.regs 1)) 2 .nil,retired m.heap old⟩

theorem retire_run (m : Memory) (old : Cell) (alive : HasPayload m.heap old) (arg : m.regs 6=.ptr old.addr) :
    Trace (machine retireCode) (state retireCode (entry retireCode 0) m) (state retireCode (entry retireCode 1) (afterRetire m old)) 6 m.heap.keys.card := by
  obtain ⟨row,live,addr⟩ := fetch alive.1
  obtain ⟨_,base,_,_⟩ := alive.2
  have bs : old.base∈m.heap := Finmap.mem_of_lookup_eq_some base
  have live' : old.addr∈m.heap.erase old.base := Finmap.mem_erase.mpr ⟨(base_not_shell alive.2 alive).symm,Finmap.mem_of_lookup_eq_some live⟩
  have go := block retireCode (b:=0) (dst:=1) (m:=m) (n:=afterRetire m old)
    (by simp [retireCode,runOps,Op.apply,arg,live,addr,bs,live',afterRetire,retired,Function.update]) rfl
  simpa [retireCode,Op.allocations] using go

end DCH.Merger.Physical.SourceSplice
