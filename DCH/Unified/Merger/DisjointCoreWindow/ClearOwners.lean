module
public import DCH.Unified.Merger.DisjointCoreWindow.SaveRun
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

open PerturbCmp
def clearOwners : Routine 35 10 :=
  .seq 5 (saveDamaged.toRoutine 5) (retireBatch ports)
def clearOwnersRoutine : Routine R_win 10 := (clearOwners.bank 89).bank spare

structure OwnersCleared (x : Data) (lo v hi : Loc) (root : ℕ) (before f : Heap) (s : Wide) : Prop where
  nodes : s.reg 16 = .ptr v.node ∧ s.reg 17 = .ptr lo.node ∧ s.reg 18 = .ptr hi.node
  parts : ∃ h tab k table saved, LiveGraph x root h before tab ∧
    ReleaseLog x before tab ∅ k table ((damageOwners x lo v hi).image OwnerRec.addr) ∧
    Split s.heap saved (k ∪ f) ∧ k.Disjoint f ∧
    ∃ t I J, TieBookWrapper.Padded I J ∧ Certificate t J x ∧ Snapshot x t lo v hi saved (s.reg 19)

variable {x : Data} {r : ℕ} {h g f : Heap} {tab : IncidentTable}
  {I : Inputs} {K : Finset Point} {u : Name} {lo hi : Loc}
  {a : Anchors} {b : Bool} {pkt root : Word}

theorem clearOwners_runs {s : Wide} (live : LiveGraph x r h g tab) (l : Logical x I K u)
    (sp : Split s.heap g f) (args : PortsReady a pkt root s)
    (n : DisjointCoreFront.Neighbors x b a lo hi) (data : DamageRead x lo a.pivot hi s) :
    ∃ t, clearOwners.Runs s t 572 (s.size+12) ∧ OwnersCleared x lo a.pivot hi r g f t ∧
      (∀ k : Fin 35, 20 ≤ k.val → t.reg k = s.reg k) := by
  obtain ⟨p,pad,c,_⟩ := l.geometry.exists
  obtain ⟨w,saved,one,split,tape,pointers,save⟩ := saveDamaged_runs live l pad c sp args n data
  rw [sp.eq] at split
  obtain ⟨part,sep⟩ := split.swap sp.sep
  have arg (j : Fin 6) : OwnerHeader x (s.reg (ownerPort j)) (w.reg (headerPort j)) := by
    rw [save _ (by simp [headerPort];omega)];exact data.headers j
  obtain ⟨t,k,table,two,final,log,keep⟩ := retireBatch_runs (js:=ports) live .start part
    (fun j => s.reg (ownerPort j)) (fun j _ => arg j)
  rw [Finset.empty_union,portTargets,data.image] at log
  obtain ⟨out,dis⟩ := final.swap sep
  have same (i : Fin 35) (m : 16 ≤ i.val) : t.reg i = w.reg i := by
    let q : Fin 19 := ⟨i.val-16,by omega⟩
    have eq : Fin.natAdd 16 q = i := Fin.ext (Nat.add_sub_of_le m)
    rw [← eq];exact congrFun keep q
  rw [← same 19 (by decide)] at tape
  exact ⟨t,(Routine.seq_runs 5 one two).mono le_rfl (max_le le_rfl one.output_size),
    ⟨⟨(same 16 (by decide)).trans pointers.pivot,(same 17 (by decide)).trans pointers.west,
      (same 18 (by decide)).trans pointers.east⟩,h,tab,k,table,saved,live,log,out,dis,p,I,_,pad,c,tape⟩,
    fun i m => (same i (by omega)).trans (save i m)⟩

theorem clearOwnersRoutine_runs {s : Store R_win 10} {D : Directory} {cost : ℕ} {p : Point}
    (st : PreparedWindow D r I K u cost b p pkt g f x a lo hi (mainBank s)) :
    ∃ t, clearOwnersRoutine.Runs s t 572 (s.size+12) ∧
      OwnersCleared x lo a.pivot hi r g f (mainBank t) ∧
      (mainBank t).reg 30 = pkt ∧ (mainBank t).reg 31 = .ptr r ∧
      (∀ j, (mainBank t).reg (headerPort j) = (mainBank s).reg (headerPort j)) ∧
      (detailBank t).reg = (detailBank s).reg := by
  obtain ⟨_,_,live,_⟩ := st.layout
  obtain ⟨v,go,out,keep⟩ := clearOwners_runs live st.logic st.frame st.regs st.near st.owners
  let extra := (detailBank s).reg
  have run := clearOwners.bank_runs extra go
  rw [show (mainBank s).extend extra = windowBank s from Store.extend_base (R:=35) (K:=89) _] at run
  let ext := s.extra (R:=124) (K:=spare)
  have call := (clearOwners.bank 89).bank_runs ext run
  rw [show (windowBank s).extend ext = s from Store.extend_base _] at call
  have eq : mainBank ((v.extend extra).extend ext) = v := by
    unfold mainBank leftStore windowBank
    rw [Store.base_extend,Store.base_extend]
  refine ⟨_,call,?_⟩
  rw [eq]
  refine ⟨out,(keep _ (by decide)).trans st.regs.packetPtr,(keep _ (by decide)).trans
    st.regs.rootPtr,fun j => keep _ (by simp [headerPort];omega),?_⟩
  unfold detailBank rightStore windowBank
  rw [Store.base_extend]
  funext i
  exact MergerBands.Banks.right_reg v.reg extra v.heap i

end DCH.Unified.Merger.DisjointCoreWindow
