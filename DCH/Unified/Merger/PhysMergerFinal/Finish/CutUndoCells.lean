module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Eraser
import Mathlib.Tactic

/-! A cut edit removes only matching header pointers, without assuming packed reverse links. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace CutUndo
variable {h g k : Heap} {m n : Store 80 10}
open FingerTree24Mut (Step)
abbrev Predicate := ℕ → Fin 10 → Word → Prop
abbrev ReadsAs (r s : Regs) := ∀ i, i ≠ 3 → s i = r i

variable {P Q : Predicate} {j : Fin 10} {addr : ℕ} {site key : Reg} {wrd : Word}
  {js : List (Fin 10)} {a₀ b₀ : Word} {hi_ : Bool}

structure Edits (h g : Heap) (P : Predicate) : Prop where
  keys : g.keys = h.keys
  read : ∀ i r, h.lookup i = some r →
    ∃ q, g.lookup i = some q ∧ ∀ j, q j = if P i j (r j) then .nil else r j

theorem Edits.stay (h : Heap) (no : ∀ i j w, ¬P i j w) : Edits h h P :=
  ⟨rfl,fun _ _ lk => ⟨_,lk,fun _ => (ite_eq_right (no _ _ _)).symm⟩⟩

theorem Edits.congr (a : Edits h g P) (eq : ∀ i j w, P i j w ↔ Q i j w) : Edits h g Q := by
  rwa [show Q = P from funext fun i => funext fun j => funext fun w => (propext (eq i j w)).symm]

theorem Edits.seq (a : Edits h g P) (b : Edits g k Q) :
    Edits h k (fun i j w => P i j w ∨ Q i j w) := by
  refine ⟨b.keys.trans a.keys,?_⟩
  intro i r rd
  obtain ⟨_,lk,one⟩ := a.read _ _ rd
  obtain ⟨_,out,two⟩ := b.read _ _ lk
  refine ⟨_,out,fun j => ?_⟩
  rw [two,one]
  split_ifs <;> first | rfl | tauto

theorem Edits.keep (a : Edits h g P) (m : addr ∈ h) : addr ∈ g := by
  rwa [←Finmap.mem_keys,a.keys,Finmap.mem_keys]

theorem Edits.away (a : Edits h g P) (no : ∀ j w, ¬P addr j w) :
    g.lookup addr = h.lookup addr := by
  cases eq : h.lookup addr with
  | none =>
    rw [Finmap.lookup_eq_none,←Finmap.mem_keys,a.keys,Finmap.mem_keys]
    exact Finmap.lookup_eq_none.mp eq
  | some r =>
    obtain ⟨_,lk,same⟩ := a.read _ _ eq
    rw [lk]
    exact congrArg some (funext fun j => (same j).trans (ite_eq_right (no _ _)))

theorem clearAt_exec (nil : m.reg 0 = .nil) (live : addr ∈ m.heap)
    (ptr : m.reg key = .ptr addr) (ref_ : m.reg site = wrd) (f : Fin 10)
    (bigK : key ≠ 3) (bigS : site ≠ 3) :
    ∃ n, (clearAt key site f).exec m = some n ∧ ReadsAs m.reg n.reg ∧
      Edits m.heap n.heap (fun i j w => i = addr ∧ j = f ∧ w = wrd) := by
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp live
  let u := m.put 3 (r f)
  have keep : ReadsAs m.reg u.reg := fun _ n => Function.update_of_ne n ..
  have load : (Step.read key f 3).exec m = some u := by simp [Step.exec,ptr,rd,u]
  rw [clearAt,Step.exec,load,Option.bind_some,Step.exec,show u.reg 3 = r f from rfl,
    keep site bigS,ref_]
  split
  next yes =>
    refine ⟨⟨u.reg,m.heap.insert addr (Function.update r f .nil)⟩,?_,keep,?_,?_⟩
    · simp [Step.exec,keep key bigK,keep 0 (by decide),nil,ptr,show u.heap = m.heap from rfl,rd]
    · exact (FingerTree24Mut.keys_insert_eq ..).trans (Finset.insert_eq_of_mem (Finmap.mem_keys.mpr live))
    intro i q lk
    by_cases eq : i = addr
    · subst i
      cases Option.some.inj (lk.symm.trans rd)
      refine ⟨_,Finmap.lookup_insert _,?_⟩
      intro j
      by_cases ne : j = f
      · subst j; simp [yes]
      simp [ne]
    exact ⟨_,(Finmap.lookup_insert_of_ne _ eq).trans lk,fun _ => by simp [eq]⟩
  next no =>
    refine ⟨_,rfl,keep,rfl,?_⟩
    intro i q lk
    refine ⟨_,lk,fun j => (ite_eq_right ?_).symm⟩
    rintro ⟨rfl,rfl,e⟩
    cases Option.some.inj (lk.symm.trans rd)
    contradiction

theorem clearAll_exec (nil : m.reg 0 = .nil) (live : addr ∈ m.heap)
    (ptr : m.reg key = .ptr addr) (ref_ : m.reg site = wrd)
    (bigK : key ≠ 3) (bigS : site ≠ 3) (js : List (Fin 10)) :
    ∃ n, (clearAll key site js).exec m = some n ∧ ReadsAs m.reg n.reg ∧
      Edits m.heap n.heap (fun i j w => i = addr ∧ j ∈ js ∧ w = wrd) := by
  induction js generalizing m with
  | nil => exact ⟨_,rfl,fun _ _ => rfl,Edits.stay _ (by simp)⟩
  | cons j js ih =>
    obtain ⟨u,a,left,step⟩ := clearAt_exec nil live ptr ref_ j bigK bigS
    obtain ⟨v,b,right,more⟩ := ih ((left _ (by decide)).trans nil) (step.keep live)
      ((left _ bigK).trans ptr) ((left _ bigS).trans ref_)
    refine ⟨_,?_,fun i n => (right _ n).trans (left _ n),(step.seq more).congr ?_⟩
    · rw [clearAll,Step.exec,a,Option.bind_some,b]
    intro i f w
    simp only [List.mem_cons]
    tauto

end CutUndo

end DCH.Unified.Merger.PhysMergerFinal.Finish
