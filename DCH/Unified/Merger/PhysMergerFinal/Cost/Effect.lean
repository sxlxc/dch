module
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Program
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Cost
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront
open TieBookWrapper (Heap Row Mem Split)
open MergerBands GuardWindow GuardWindowBridge Schedule Queue
open FingerTree24Mut (Step)
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

open PointerBridgeSearch (bypassField)

abbrev Key := Fin 6 × Bool

def src (c : Key) := slot c.1 (if c.2 then 3 else 2)
def dst (c : Key) := slot c.1 (if c.2 then 1 else 0)
def aim (w : Words) (c : Key) : Fin 32 :=
  if w (dst c) = w 1 then (if c.2 then 2 else 3) else dst c
def enabled (w : Words) (c : Key) : Prop :=
  w (slot c.1 3) ≠ w 4 ∧ w (src c) ≠ w 1 ∧ w (src c) ≠ w (aim w c)
def Writes (w : Words) (cs : List Key) (i : ℕ) (k : Fin 10) (v : Word) :=
  ∃ c ∈ cs, enabled w c ∧ w (src c) = .ptr i ∧ k = bypassField c.2 ∧ v = w (aim w c)

def Readable (w : Words) (h : Heap) :=
  ∀ c, enabled w c → ∃ i ∈ h.keys, w (src c) = .ptr i

structure Effect (w : Words) (cs : List Key) (erase : Bool) (h g : Heap) : Prop where
  keys : g.keys = h.keys
  read : ∀ i r, h.lookup i = some r → ∃ q, g.lookup i = some q ∧
    ∀ k, (∃ v, Writes w cs i k v ∧ q k = (if erase then w 4 else v)) ∨
      ((∀ v, ¬Writes w cs i k v) ∧ q k = r k)

variable {w : Words} {c : Key} {i : ℕ} {h g t : Heap} {r : Row} {cs : List Key} {erase : Bool}

theorem disabled_exec (off : ¬enabled w c) :
    (operation c.1 c.2 erase).exec ⟨w,h⟩ = some ⟨w,h⟩ := by
  unfold operation
  by_cases live : w (slot c.1 3) = w 4
  · exact Step.exec_ifEq_true live rfl
  apply Step.exec_ifEq_false live
  by_cases hit : w (src c) = w 1
  · exact Step.exec_ifEq_true hit rfl
  apply Step.exec_ifEq_false hit
  have next : w (src c) = w (aim w c) := by
    by_contra n;exact off ⟨live,hit,n⟩
  unfold aim at next
  split at next
  next e => exact Step.exec_ifEq_true e (Step.exec_ifEq_true next rfl)
  next e => exact Step.exec_ifEq_false e (Step.exec_ifEq_true next rfl)

theorem enabled_exec (on_ : enabled w c) (p : w (src c) = .ptr i) (lk : h.lookup i = some r) :
    (operation c.1 c.2 erase).exec ⟨w,h⟩ = some ⟨w,h.insert i
      (Function.update r (bypassField c.2) (if erase then w 4 else w (aim w c)))⟩ := by
  obtain ⟨live,hit,ne⟩ := on_
  unfold operation
  apply Step.exec_ifEq_false live
  apply Step.exec_ifEq_false hit
  unfold aim at ne ⊢
  unfold src at p
  split at ne
  next e =>
    rw [ite_eq_left e]
    apply Step.exec_ifEq_true e
    apply Step.exec_ifEq_false ne
    cases erase <;> simp [Step.exec,p,lk]
  next e =>
    rw [ite_eq_right e]
    apply Step.exec_ifEq_false e
    apply Step.exec_ifEq_false ne
    cases erase <;> simp [Step.exec,p,lk,dst]

theorem operation_exec (live : Readable w h) :
    ∃ g, (operation c.1 c.2 erase).exec ⟨w,h⟩ = some ⟨w,g⟩ ∧ Effect w [c] erase h g := by
  by_cases on_ : enabled w c
  · obtain ⟨a,ma,p⟩ := live c on_
    obtain ⟨u,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp ma)
    refine ⟨_,enabled_exec on_ p lk,by rw [keys_insert_eq,Finset.insert_eq_of_mem ma],?_⟩
    intro i r rd
    by_cases e : i = a
    · subst i
      obtain rfl := Option.some.inj (lk.symm.trans rd)
      refine ⟨_,Finmap.lookup_insert _,fun k => ?_⟩
      by_cases f : k = bypassField c.2
      · exact .inl ⟨_,⟨_,List.mem_singleton_self _,on_,p,f,rfl⟩,by simp [f]⟩
      exact .inr ⟨by simp [Writes,f],by simp [f]⟩
    exact ⟨_,(Finmap.lookup_insert_of_ne _ e).trans rd,fun k =>
      .inr ⟨by simp [Writes,p,Ne.symm e],rfl⟩⟩
  exact ⟨_,disabled_exec on_,rfl,fun i r rd => ⟨_,rd,fun k => .inr ⟨by simp [Writes,on_],rfl⟩⟩⟩

theorem Effect.cons (a : Effect w [c] erase h g) (b : Effect w cs erase g t) :
    Effect w (c::cs) erase h t := by
  refine ⟨b.keys.trans a.keys,?_⟩
  intro i r rd
  obtain ⟨u,lk,p⟩ := a.read i r rd
  obtain ⟨v,out,q⟩ := b.read i u lk
  refine ⟨_,out,fun k => ?_⟩
  rcases q k with ⟨z,⟨j,m,act⟩,eq⟩|⟨off,eq⟩
  · exact .inl ⟨z,⟨j,.tail _ m,act⟩,eq⟩
  rcases p k with ⟨z,⟨j,m,act⟩,val⟩|⟨abs,val⟩
  · exact .inl ⟨z,⟨j,List.mem_cons.mpr (.inl (List.mem_singleton.mp m)),act⟩,eq.trans val⟩
  refine .inr ⟨?_,eq.trans val⟩
  rintro z ⟨j,m,act⟩
  rcases List.mem_cons.mp m with rfl|n
  · exact abs z ⟨_,List.mem_cons_self,act⟩
  exact off z ⟨_,n,act⟩

theorem batch_exec (live : Readable w h) :
    ∃ g, (batch erase cs).exec ⟨w,h⟩ = some ⟨w,g⟩ ∧ Effect w cs erase h g := by
  induction cs generalizing h with
  | nil => exact ⟨_,rfl,rfl,fun i r rd => ⟨_,rd,fun k => .inr ⟨by simp [Writes],rfl⟩⟩⟩
  | cons c cs ih =>
    obtain ⟨u,run,e⟩ := operation_exec (c:=c) (erase:=erase) live
    obtain ⟨v,go,z⟩ := ih (h:=u) (by unfold Readable;rw [e.keys];exact live)
    exact ⟨_,Step.exec_seq run go,e.cons z⟩

theorem patch_runs (erase : Bool) (live : Readable w h) :
    ∃ g, (patch erase).Runs ⟨w,h⟩ ⟨w,g⟩ 950 h.keys.card ∧ Effect w cells erase h g := by
  obtain ⟨g,ev,out⟩ := batch_exec (erase:=erase) (cs:=cells) live
  exact ⟨_,(Step.sound _ 4 ev).1.mono (by cases erase <;> decide) le_rfl,out⟩

end DCH.Unified.Merger.PhysMergerFinal.Cost
