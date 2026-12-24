module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Peel
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


def stageSingleton (back : Bool) : Step R 10 :=
  .seq (.clear rNull) (.seq (.read rItem (inward back) reg21) singleStep)

def feedOne (back : Bool) := Routine.seq gReg ((stageSingleton back).toRoutine rGuard |>.bank 4) (callJoin back)
def feedCost := callCost + C_pot_join + 20

variable {s : Mem} {a b c f : Rows} {m : Item} {back : Bool} {ys : List Item} {q : ℕ}

theorem feedOne_runs {host : ℕ} {row : Record}
    (hh : s.heap = c ∪ (b ∪ f)) (dc : c.Disjoint (b ∪ f)) (db : b.Disjoint f)
    (kc : c.keys = {m.addr}) (ic : ItemStored c host m) (hl : c.lookup m.addr = some row)
    (gm : s.reg srcItem = .ptr m.addr) (acc : Model (s.reg accRoot) ys q b)
    (ep : s.reg accItem = endWord (!back) ys)
    (lt : ∀ y ∈ ys, if back then m.key < y.key else y.key < m.key) :
    ∃ t z q' k, (feedOne back).Runs s t k (f.keys.card + 2*(ys.length+1) + 1) ∧
      t.heap = z ∪ f ∧ z.Disjoint f ∧ Model (t.reg accRoot) (atEnd (!back) ys m) q' z ∧
      t.reg srcRoot = s.reg srcRoot ∧ t.reg srcItem = row (inward back) ∧
      t.reg accItem = endWord (!back) (atEnd (!back) ys m) ∧ t.reg stopReg = s.reg stopReg ∧
      k + 2 + C_pot_join * q' ≤ C_pot_join * q + feedCost := by
  let u := s.base.put rNull .nil
  let v := u.put reg21 (row (inward back))
  have hv : v.heap = c ∪ (b ∪ f) := hh
  have rd := Step.exec_read rItem (inward back) reg21 (s := u) gm
    (by change s.heap.lookup _ = some row; rw [hh]; exact lookup_union_owned hl)
  obtain ⟨w,d,p,ex,hw,dd,gp,keep,one⟩ := singleStep_exec hv dc kc ic gm rfl
  have setup : (stageSingleton back).exec s.base = some w :=
    Step.exec_seq (Step.exec_clear _ _) (Step.exec_seq rd ex)
  obtain ⟨x,run,hx,rx,save⟩ := bankRun ((stageSingleton back).sound rGuard setup).1
  have heap : x.heap = d ∪ b ∪ f := by rw [hx,hw,Finmap.union_assoc]
  obtain ⟨dab,daf⟩ := (Finmap.disjoint_union_right ..).mp dd
  have root : x.reg accRoot = s.reg accRoot := (rx _).trans (keep _ (by decide))
  obtain ⟨t,z,q',k,call,ht,dz,model,rs,ri,ai,stop,cost⟩ :=
    callJoin_runs (back := back) one (by rw [root]; exact acc : Model (x.reg accRoot) ys q b)
      ((rx _).trans ((keep _ (by decide)).trans gm)) ((rx _).trans gp)
      ((rx _).trans ((keep _ (by decide)).trans ep)) heap dab
      ((Finmap.disjoint_union_left ..).mpr ⟨daf,db⟩) lt
  have full := Routine.seq_runs gReg run call
  refine ⟨t,z,q',_,full.mono le_rfl ?_,ht,dz,model,rs.trans ((rx _).trans (keep _ (by decide))),
    ri.trans ((rx _).trans (keep _ (by decide))),ai.trans (atEnd_word ..).symm,
    stop.trans (save _ (by decide)),?_⟩
  · have sz := model.card_le
    rw [atEnd_length] at sz
    have sb := acc.card_le
    have sd := one.card_le
    rw [List.length_singleton] at sd
    change max (s.size + 1) (max x.size (t.size+1)) ≤ _
    rw [Store.size,hh,rows_union_card dc,rows_union_card db,kc,Finset.card_singleton,
      Store.size,hx,hw,rows_union_card dd,rows_union_card db,Store.size,ht,rows_union_card dz]
    omega
  · have co : (stageSingleton back).cost = 17 := rfl
    rw [co]; rw [Nat.mul_add,Nat.mul_one] at cost
    unfold feedCost; omega

theorem noRows (ke : a.keys = ∅) : a = ∅ := by
  apply Finmap.ext_lookup; intro i
  have n : i ∉ a := fun hi => by have := Finmap.mem_keys.mpr hi; simp [ke] at this
  simp [Finmap.lookup_eq_none.mpr n]
