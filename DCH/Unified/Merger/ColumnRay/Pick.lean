module
public import DCH.Unified.Merger.ColumnRay.Endpoints
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay.Exact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

def pick (a b m c d dst : Fin 32) : Step R_tp 10 :=
  .seq (.ifEq (high m) (high 26) (.clear (port dst)) (.read (high m) payloadField (port dst)))
    (.ifEq (high a) (high 26)
      (.ifEq (high b) (high 26)
        (.ifEq (port dst) (high 26)
          (.ifEq (high c) (high 26) (.copy (high d) (port dst)) (.copy (high c) (port dst)))
          .skip)
        (.copy (high b) (port dst)))
      (.copy (high a) (port dst)))

variable {s : StoreCol} {a b m c d : Fin 32} {v : Window} {x y z o : Word} {mid : Word}
theorem pick_exec (dst : Fin 32) (nil : bankRegs s 26 = .nil)
    (ha : bankRegs s a = x) (hb : bankRegs s b = y) (hc : bankRegs s c = z)
    (hd : bankRegs s d = o)
    (payload : (bankRegs s m = .nil ∧ mid = .nil) ∨
      ∃ i row, bankRegs s m = .ptr i ∧ s.heap.lookup i = some row ∧ row payloadField = mid) :
    (pick a b m c d dst).exec s = some (s.put (port dst) (choose x y mid z o)) := by
  have form (i) : s.reg (high i) = bankRegs s i := rfl
  have away (i) : high i ≠ port dst := apart _ _
  rcases payload with ⟨e,rfl⟩|⟨i,r,e,lk,h⟩ <;>
    simp [pick,Step.exec,Store.put,choose,prefer, *] <;>
    split_ifs <;> simp_all

def pickBoth : Step R_tp 10 := .seq (pick 19 18 31 17 16 16) (pick 20 21 28 22 23 17)
theorem pickBoth_runs {l r f : Rows} {p q : ℕ} (pair : Pair s v l r p q)
    (heap : s.heap = l ∪ r ∪ f) (dl : l.Disjoint r) (nil : bankRegs s 26 = .nil) :
    ∃ t, (pickBoth.toRoutine (port 27)).Runs s t 17 s.size ∧ Same s t ∧
      (low t).reg 16 = .ptr v.l.addr ∧ (low t).reg 17 = .ptr v.r.addr := by
  obtain ⟨g,m,h,⟨a,b,c,d⟩,tree⟩ := pair.1.model
  obtain ⟨g',m',h',⟨a',b',c',d'⟩,tree'⟩ := pair.2.model
  have left : CertRefine.Seed.Contains l s.heap := by
    rw [heap];exact fun _ _ lk => lookup_union_owned (lookup_union_owned lk)
  have right : CertRefine.Seed.Contains r s.heap := by
    rw [heap];exact fun _ _ lk => lookup_union_owned (included (o:=l) rfl dl _ _ lk)
  have one := pick_exec (m:=31) 16 nil d c b a (payloadEnd tree left true)
  have le : Direct.last v.left = .ptr v.l.addr := by
    simp [Window.left,Direct.last,DCH.Unified.JoinDelete.optPtr]
  change (pick _ _ _ _ _ _).exec s = some (s.put _ (choose _ _ (Direct.last m) _ _)) at one
  rw [←(top h).1,le] at one
  let u := s.put (port 16) (.ptr v.l.addr)
  have k : bankRegs u = bankRegs s := by funext i;simp [u,bankRegs,Fusion.reg_saved,Store.put,apart]
  have two : (pick 20 21 28 22 23 17).exec u = some (u.put (port 17) (.ptr v.r.addr)) := by
    have e := pick_exec (s:=u) (m:=28) 17 ((congrFun k 26).trans nil)
      ((congrFun k 20).trans a') ((congrFun k 21).trans b') ((congrFun k 22).trans c')
      ((congrFun k 23).trans d') (mid:=Direct.first m')
      (by rw [k];exact payloadEnd tree' right false)
    rw [←(top h').2] at e;exact e
  have ex : pickBoth.exec s = some (u.put (port 17) (.ptr v.r.addr)) := Step.exec_seq one two
  refine ⟨_,(Step.sound _ _ ex).1.mono (by decide) le_rfl,⟨rfl,?_⟩,?_,?_⟩
  · funext i;simp [u,bankRegs,Fusion.reg_saved,Store.put,apart]
  all_goals simp (disch := first | apply Fusion.slots_ne;decide | apply Fusion.ports;decide | exact apart _ _ | exact Fusion.separate _ _) [Fusion.reg_low,u,Store.put]

end DCH.Unified.Merger.ColumnRay.Exact
