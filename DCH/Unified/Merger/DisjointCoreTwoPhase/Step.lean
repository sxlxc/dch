module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Branch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open Dispatch

structure SiteReady (s : State) (z : SiteData) (p q l r w : Word) : Prop where
  cur : (low s).reg 0 = .ptr z.addr
  site : s.heap.lookup z.addr = some (siteRow z p q l r w)
  lo : ∃ a, s.heap.lookup z.lo.addr = some (boundRow z.lo a)
  hi : ∃ b, s.heap.lookup z.hi.addr = some (boundRow z.hi b)
  localData : ∀ u, Popped s u z p q l r w → LocalInput s u z p q l r w (action z)

def stepFee (z : SiteData) := 77 + branchFee (action z)

variable {s : State} {z : SiteData} {p q l r w : Word}

theorem stepSiteRoutine_runs (data : SiteReady s z p q l r w) :
    ∃ t k sites spent u,
      stepSiteRoutine.Runs s t k (s.size + extraSpace z (action z)) ∧
      Popped s u z p q l r w ∧ LocalOutput s u t z l r w (action z) sites spent ∧
      k + archiveReserve sites ≤ siteReserve z + C_slice*spent + stepFee z := by
  obtain ⟨a,lo⟩ := data.lo
  obtain ⟨b,hi⟩ := data.hi
  obtain ⟨v,one,save,heap,pos,tail,flag,root,tag⟩ :=
    popAndClassifyRoutine_runs data.cur data.site lo hi
  have pop : Popped s v z p q l r w := ⟨heap,save,pos,tail,flag,root,tag,one.output_size⟩
  have mem : action z ∈ Dispatch.tags ∨ action z = .reopen := by
    generalize action z = a
    cases a <;> (repeat' (rename_i bit; cases bit)) <;> simp [Dispatch.tags]
  obtain ⟨u,ready,call⟩ := route_runs branch Dispatch.tags pop mem
  obtain ⟨t,k,sites,spent,two,out,fee⟩ := branch_runs ready (data.localData u ready)
  have go := call (Nat.le_add_right _ _) two
  exact ⟨t,_,sites,spent,u,(Routine.seq_runs (port 27) one go).mono le_rfl
    (max_le (Nat.le_add_right _ _) le_rfl),ready,out,by
      rw [show Dispatch.tags.length = 7 by rfl,stepFee];omega⟩

theorem LocalOutput.head {t u : State} {sites : List SiteData} {spent : ℕ}
    (out : LocalOutput s u t z l r w (action z) sites spent) :
    ((low t).reg 0 = w ∧ sites.length = 1) ∨
      ∃ y ∈ sites, (low t).reg 0 = .ptr y.addr := by
  generalize action z = act at out
  cases out with
  | ray head _ eq => subst_vars;right;exact ⟨_,List.mem_cons_self,by
      unfold Scan.finished;split <;> exact head⟩
  | probe _ _ shape =>
    rcases shape with ⟨a,b⟩ | ⟨x,y,rfl,h,_⟩
    · exact .inl ⟨b,a⟩
    exact .inr ⟨x,List.mem_cons_self,h⟩
  | reversed _ _ _ _ head => exact .inl ⟨head,rfl⟩
  | walk result => exact .inr ⟨_,List.mem_cons_self,result.head⟩
  | reopen head => exact .inr ⟨_,List.mem_cons_self,head⟩
  | terminal _ _ _ _ head => exact .inl ⟨head,rfl⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase
