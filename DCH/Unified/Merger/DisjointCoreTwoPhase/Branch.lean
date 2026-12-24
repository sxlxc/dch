module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Actions
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open Dispatch DisjointCoreTwoPhase.Scan
open DCH.Unified.JoinDelete (rCopy_runs)

def branchFee : Action → ℕ
  | .ray _ => 71
  | .probe _ => probeFee + 129
  | .walk _ => 55
  | .reopen => probeFee + 129
  | .terminal => 92

def extraSpace (z : SiteData) : Action → ℕ
  | .probe _ => 6 + fastSplitter.C * (1+z.entries.length)
  | .terminal => 1
  | .ray _ => 0
  | .reopen => 6 + fastSplitter.C * (1+z.entries.length)
  | .walk _ => 2

variable {s u : State} {z : SiteData} {p q l r w : Word} {act : Action}

theorem branch_runs (pop : Popped s u z p q l r w) (input : LocalInput s u z p q l r w act) :
    ∃ t k sites spent, (branch act).Runs u t k (s.size + extraSpace z act) ∧
      LocalOutput s u t z l r w act sites spent ∧
      k + archiveReserve sites ≤ siteReserve z + C_slice*spent + branchFee act := by
  have sz := pop.size
  cases input with
  | @ray back d a b stop vs S T G τ c input geom =>
    obtain ⟨v,one,save,hp,pos⟩ := requeue_runs pop.ptr pop.tail pop.heap input.scan.site
    obtain ⟨rt,t,k,two,keep,head,_,site,bound,line,match_,len,cost⟩ :=
      rayRoutine_runs pos (hp.symm ▸ input)
    rw [hp] at cost
    let y := finished z back d a b rt
    have tail : field t.heap z.addr 9 = w := by
      rw [← show y.addr = z.addr by unfold y; cases back <;> rfl]
      rw [field,site];rfl
    have less : sliceLen t.heap (back,y) - 1 < sliceLen s.heap (back,z) := by
      obtain ⟨f,inc,_,_,_,path⟩ := input.scan.chain
      rw [len,Nat.add_sub_cancel,sliceLen_eq input.scan.site input.scan.bound (path_mono path inc)]
      cases vs with
      | nil =>
        obtain ⟨_,_,_,_,hit⟩ := input.source
        simp only [lastAt] at hit
        cases hit
      | cons v vs =>
        rw [rest,List.length_cons];split
        · exact Nat.lt_succ_of_le (rest_le ..)
        exact Nat.lt_succ_self _
    refine ⟨t,_,_,_,(Routine.seq_runs (port 27) one two).mono le_rfl
      (by have := one.output_size;omega),.ray head tail rfl input.scan.pending bound line (match_ geom) less
      (keep.trans save),?_⟩
    rw [Nat.mul_sub,branchFee,show archiveReserve [y] = siteReserve y by simp [archiveReserve]]
    unfold y at *
    omega
  | probe data =>
    obtain ⟨t,v,k,sites,run,bank,h,ans,shape,cost⟩ := probeBranch_runs pop.ptr data
    exact ⟨t,_,_,0,run.mono le_rfl (by rw [extraSpace];omega),.probe h ans shape bank,
      by rw [branchFee];omega⟩
  | @walk back n f x pre xs ks vs hd cursor target tail live first rep part phi cut len rest size
      c phy pool es events τ S T G e neighbor rows issue geom =>
    obtain ⟨t,k,y,run,result,emitted,short,keep,pay⟩ :=
      Walk.emit_runs rows issue pop.ptr hd cursor target tail live first rep part phi cut len rest size
    have hit : (boundary y back).matches τ back (.equality e) := by
      rw [result.changed]
      exact ⟨rfl,geom.vertex,c.line,rfl,geom.edge,geom.meet⟩
    exact ⟨t,_,_,0,run.mono le_rfl (by rw [extraSpace];omega),
      .walk result geom hit short keep emitted.clear,
      by simp [archiveReserve,branchFee];omega⟩
  | reversed miss data =>
    obtain ⟨t,k,go,hp,bank,head,fee⟩ := Walk.miss_runs pop.ptr miss data
    exact ⟨t,k,_,0,go.mono le_rfl (by omega),.reversed miss data hp bank head,
      by simpa [archiveReserve,branchFee] using fee⟩
  | reopen data =>
    obtain ⟨t,v,k,x,y,run,bank,h,ans,ptr,link,last,len,lo,hi,a,b,cost⟩ :=
      reopenRoutine_runs pop.ptr data
    exact ⟨t,_,_,0,run.mono le_rfl (by rw [extraSpace];omega),
      .reopen ptr h ans link last len data.inverted ⟨lo,hi⟩ ⟨a,b⟩ bank,
      by rw [branchFee];omega⟩
  | terminal data tail nil emp items =>
    obtain ⟨v,one,keep,events,seq,nd,size,head,lo,hi,closed,pay,frame⟩ :=
      terminalRoutine_runs data (pop.handle.trans nil) emp items
    let j := v.put (slot (Emit.source 3)) (v.reg (port 3))
    let t := j.put (port 0) (j.reg (slot (arg 8)))
    have two := rCopy_runs v (port 3) (slot (Emit.source 3))
    have three := rCopy_runs j (slot (arg 8)) (port 0)
    have ptr : (low t).reg 0 = w := by
      have n : slot (arg 8) ≠ slot (Emit.source 3) := by
        intro h
        have v := congrArg Fin.val h
        change Color.R + 8 = Color.R + 13 at v
        omega
      rw [← tail,← keep]
      change t.reg (port 0) = v.reg (slot (arg 8))
      simp [t,j,Store.put,n]
    have ev : saved t (Emit.source 3) = (low v).reg 3 := by
      change t.reg (slot (Emit.source 3)) = v.reg (port 3)
      simp [t,j,Store.put,apart]
    have run : (Routine.seq (port 27) terminalRoutine (.seq (port 27)
        (DCH.Unified.JoinDelete.rCopy (port 3) (slot (Emit.source 3)))
        (DCH.Unified.JoinDelete.rCopy (slot (arg 8)) (port 0)))).Runs u t 90 (s.size+1) :=
      (Routine.seq_runs (port 27) one (Routine.seq_runs (port 27) two three)).mono le_rfl
        (by have := one.output_size;have eq : j.size = v.size := rfl;omega)
    have here : saved t anchor = .ptr z.addr := by
      have ne : slot anchor ≠ slot (Emit.source 3) := fun eq =>
        (by decide : anchor.val ≠ (Emit.source 3).val) (Nat.add_left_cancel (congrArg Fin.val eq))
      change t.reg (slot anchor) = _
      simp only [t,j,Store.put,Function.update_of_ne (apart _ _),Function.update_of_ne ne]
      exact (congrFun keep anchor).trans data.cur
    obtain ⟨r,last,hp,regs,bank⟩ := saveHeader_runs here
    have eq : r.size = t.size := congrArg (fun h : Heap => h.keys.card) hp
    have link : saved r (arg 3) = .ptr z.addr := by rw [bank,Function.update_self]
    have stream : saved r (Emit.source 3) = _ := (show saved r (Emit.source 3) = saved t (Emit.source 3)
      by rw [bank,Function.update_of_ne (by decide : Emit.source 3 ≠ arg 3)]).trans (ev.trans events)
    refine ⟨r,_,_,0,(Routine.seq_runs (port 27) run last).mono le_rfl (max_le le_rfl run.output_size),
      .terminal data rfl (by rw [eq];exact size) rfl (by rw [regs];exact ptr)
      (hp.symm ▸ seq) stream nd (hp.symm ▸ head) (hp.symm ▸ lo) (hp.symm ▸ hi) closed link ?_ (hp.symm ▸ frame),?_⟩
    · intro i d e
      rw [bank,Function.update_of_ne d]
      have ne : slot i ≠ slot (Emit.source 3) := fun h =>
        e (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
      change t.reg (slot i) = _
      simp only [t,j,Store.put,Function.update_of_ne (apart _ _),Function.update_of_ne ne]
      exact congrFun keep i
    rw [show ∀ y, archiveReserve [y] = siteReserve y by simp [archiveReserve],branchFee]
    omega

end DCH.Unified.Merger.DisjointCoreTwoPhase
