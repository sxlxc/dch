module
public import DCH.Unified.Merger.Splitter.ClosedStage
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter.ClosedTree
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut CertRefine
open OracleArray.ProbeTree ProtectedSearch
open scoped Classical

open Junction

def stageFinish := branch 21 27 (liftCode (.skip 32 10)) (liftCode (pivotStep.toRoutine 27))
def dynamicOracleStageRoutine (oracle : Program) := seq (stageScan oracle) stageFinish

/-- Both the physical item in the current three blocks and the logical
entry at the same rank are specified. A transfer can change the address. -/
def StageReply (t : Mem) (orig xs ys zs : List Item) (c : ProtectedColoring orig.length) :
    ProtectedSearch.Outcome → Prop
  | .suspended => t.reg 29 = .nil ∧ t.reg 21 = .nil ∧
      SplitterJoin.Valid c xs.length (xs.length+ys.length) ∧ ∀ i, ¬c.Uncolored i
  | .found i => t.reg 29 = .scalar 1 ∧ c.Uncolored i ∧ (i = xs.length ∨ i = xs.length+1) ∧
      ∃ m, (xs ++ ys ++ zs)[i-1]? = some m ∧ (values orig)[i-1]? = some (m.key,m.payload) ∧
        t.reg 1 = .ptr m.addr ∧ t.reg 21 = .ptr m.addr ∧ t.reg 15 = num i ∧
        t.reg 2 = .scalar m.key ∧ t.reg 3 = m.payload

variable {s right : Mem} {orig xs ys zs : List Item} {h g b f : Rows} {p q : ℕ}
  {c : ProtectedColoring orig.length} {oracle : Program} {cost : ℕ}

def Correct (c : ProtectedColoring n) (lo hi : ℕ) : ProtectedSearch.Outcome → Prop
  | .suspended => SplitterJoin.Valid c lo hi ∧ ∀ i, ¬c.Uncolored i
  | .found i => c.Uncolored i ∧ (i = lo ∨ i = lo+1)

theorem finish_stage {out : ProtectedSearch.Outcome} (a : StageRep s right xs ys zs p q h g b f)
    (eq : values (xs ++ ys ++ zs) = values orig)
    (seen : Seen s (ptr (xs ++ ys ++ zs)) xs.length (result (Dynamic.found id out)))
    (ok : Correct c xs.length (xs.length+ys.length) out) :
    ∃ t, Run stageFinish s t 8 s.size ∧ StageRep t right xs ys zs p q h g b f ∧
      StageReply t orig xs ys zs c out := by
  cases out with
  | suspended =>
    have stop : s.reg 21 = .nil := seen.item
    exact ⟨s,(Run.yes (stop.trans a.left.null.symm) (lifted (Routine.skip_runs s))).mono
      (by decide) (by simp),a,seen.dir,stop,ok⟩
  | found i =>
    obtain ⟨hit,pos⟩ := ok
    obtain ⟨lo,hi⟩ := hit.real
    have len : (xs ++ ys ++ zs).length = orig.length := by simpa [values] using congrArg List.length eq
    have idx : i-1 < (xs ++ ys ++ zs).length := by omega
    let m := (xs ++ ys ++ zs)[i-1]
    have pt : s.reg 21 = .ptr m.addr := seen.item.trans (ptr_item lo (by omega))
    have rk : s.reg 15 = num i := seen.index
    obtain ⟨t,run,o,flag,ptr',item,rank',key,pay,stable,cur⟩ := pivot_runs a.left pt rk
      (a.access.2 m (List.getElem_mem idx))
    refine ⟨t,(Run.no (i:=21) (j:=27) (by simp [pt,a.left.null]) (lifted run)).mono le_rfl (by simp),
      ⟨o,a.rightTree,a.packet,cur.trans a.cursor,stable.trans a.last⟩,
      flag,hit,pos,m,List.getElem?_eq_getElem idx,?_,ptr',item,rank',key,pay⟩
    rw [←eq,values,List.getElem?_map,List.getElem?_eq_getElem idx];rfl

theorem dynamic_base (a : StageRep s right xs ys zs p q h g b f)
    (color : Oracle oracle cost f (s.reg 4) (s.reg 5) orig c)
    (eq : values (xs ++ ys ++ zs) = values orig)
    (valid : SplitterJoin.Valid c xs.length (xs.length+ys.length))
    (ord : ((xs ++ ys).map Item.key).Pairwise (· < ·)) :
    let ans := SplitterJoin.query c xs.length (xs.length+ys.length) valid
    ∃ t ls p' h' g' w, Run (dynamicOracleStageRoutine oracle) s t w (stagePeak b f xs ys) ∧
      StageRep t right ls (ys.drop ans.transfers) zs p' q h' g' b f ∧
      StageReply t orig ls (ys.drop ans.transfers) zs c ans.outcome ∧
      values ls = values (xs ++ ys.take ans.transfers) ∧
      w+C_pot_ins*p' ≤ C_pot_ins*p+perMove cost*(ans.transfers+1)+9 := by
  let ans := SplitterJoin.query c xs.length (xs.length+ys.length) valid
  obtain ⟨u,ls,p',h',g',w,run,rep,seen,vals,fee⟩ := stage_scan_runs a color eq valid ord
  have correct := SplitterJoin.query_correct valid
  have pos : ans.finger = xs.length + ans.transfers := correct.1
  have bound : ans.finger ≤ xs.length+ys.length := correct.2.1
  have len : ls.length = ans.finger := by
    have size : ls.length = xs.length + min ans.transfers ys.length := by
      simpa [values] using congrArg List.length vals
    omega
  have stop : ls.length + (ys.drop ans.transfers).length = xs.length + ys.length := by
    rw [List.length_drop];omega
  have full : values (ls ++ ys.drop ans.transfers ++ zs) = values orig := by
    rw [←eq]
    unfold values at vals ⊢
    rw [List.map_append,List.map_append,vals,←List.map_append,←List.map_append,
      List.append_assoc xs,List.take_append_drop]
  have ok : Correct c ls.length (ls.length+(ys.drop ans.transfers).length) ans.outcome := by
    rw [stop,len]
    have chk := correct.2.2
    change (match ans.outcome with
      | .found i => c.Uncolored i ∧ (i = ans.finger ∨ i = ans.finger+1)
      | .suspended => SplitterJoin.Valid c ans.finger (xs.length+ys.length) ∧ ∀ i, ¬c.Uncolored i) at chk
    cases e : ans.outcome <;> rw [e] at chk <;> exact chk
  obtain ⟨t,finish,final,out⟩ := finish_stage rep full seen ok
  have sz : u.size ≤ stagePeak b f xs ys := by
    obtain ⟨_,rr⟩ := run (fun _ => .nil)
    exact rr.output_size
  exact ⟨t,ls,p',h',g',_,(run.seq finish).mono le_rfl (max_le le_rfl sz),final,out,vals,by omega⟩

theorem dynamicOracleStageRoutine_runs {s : Color.State}
    (a : StageRep (base s) right xs ys zs p q h g b f)
    (color : Oracle oracle cost f (s.reg (Color.port 4)) (s.reg (Color.port 5)) orig c)
    (eq : values (xs ++ ys ++ zs) = values orig)
    (valid : SplitterJoin.Valid c xs.length (xs.length+ys.length))
    (ord : ((xs ++ ys).map Item.key).Pairwise (· < ·)) :
    let ans := SplitterJoin.query c xs.length (xs.length+ys.length) valid
    ∃ t ls p' h' g' w, (dynamicOracleStageRoutine oracle).Runs s t w (stagePeak b f xs ys) ∧
      StageRep (base t) right ls (ys.drop ans.transfers) zs p' q h' g' b f ∧
      StageReply (base t) orig ls (ys.drop ans.transfers) zs c ans.outcome ∧
      values ls = values (xs ++ ys.take ans.transfers) ∧
      w+C_pot_ins*p' ≤ C_pot_ins*p+perMove cost*(ans.transfers+1)+9 := by
  obtain ⟨u,ls,p',h',g',w,run,rep,out,vals,fee⟩ := dynamic_base a color eq valid ord
  obtain ⟨e,go⟩ := run (s.extra (R:=32))
  rw [base,Store.extend_base] at go
  exact ⟨_,ls,p',h',g',w,go,by rw [base,Store.base_extend];exact rep,
    by rw [base,Store.base_extend];exact out,vals,fee⟩

end DCH.Unified.Merger.Splitter.ClosedTree
