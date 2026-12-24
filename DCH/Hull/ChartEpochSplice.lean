module

public import DCH.Hull.ChartEpochRoster
import Mathlib.Tactic

/-! At an owner-table hit, detach the live row at register six.
The release chain is unchanged. Deleted rows can still be reclaimed
when retiring the epoch. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Roster
open PointerMachine HeapFrame RecordFields Arena
open Merger.Physical.BridgeCode (Script Atom assign ops)
open scoped Classical

abbrev Text := Script 8 6
abbrev Reg := Fin 8 → Word

variable {h frame : Rows 6} {values : Value} {e : Extra 2} {xs : List ℕ}

theorem first_inside (xs : List ℕ) : Inside xs (front xs .nil) := by
  cases xs with
  | nil => exact .inl rfl
  | cons i xs => exact .inr ⟨i,List.mem_cons_self,rfl⟩

theorem last_inside (xs : List ℕ) : Inside xs (back xs .nil) := by
  cases m : xs.getLast? with
  | none => exact .inl (by simp [back,m])
  | some i => exact .inr ⟨i,List.mem_of_getLast? m,by simp [back,m]⟩

theorem Inside.mono {ys : List ℕ} {w : Word} (hit : Inside xs w) (sub : xs⊆ys) :
    Inside ys w := hit.imp_right fun ⟨i,hi,eq⟩ => ⟨i,sub hi,eq⟩

def patch (i : Fin 8) (f : Fin 2) (v : Fin 8) : Text :=
  .branch (.equal i 7) .skip (.atom (.write i (field f) v))

theorem patch_exec (r : Reg) (ok : RowsAt h values e xs) (i : Fin 8)
    (f : Fin 2) (v : Fin 8) (nil : r 7=.nil) (hit : Inside xs (r i)) :
    (patch i f v).exec ⟨r,h ∪ frame⟩=some ⟨r,stamp h (r i) f (r v) ∪ frame⟩ := by
  rcases hit with eq | ⟨a,ha,eq⟩
  · simp [patch,Script.exec,Comparison.target,eq,nil,stamp]
  obtain ⟨row,rd,_⟩ := ok a ha
  have lookup : (h ∪ frame).lookup a=some row :=
    (Finmap.lookup_union_left (ok.allocated ha)).trans rd
  simp [patch,Script.exec,Comparison.target,eq,nil,Atom.exec,stamp,rd,lookup,Finmap.insert_union]

def splice : Text :=
  .seq (ops [.assignment (.clear 7),.read 6 3 1,.read 6 2 2])
    (.seq (patch 1 1 2) (.seq (patch 2 0 1)
      (.branch (.equal 1 7) (assign (.copy 2 0)) .skip)))

def excise (h : Rows 6) (pre post : List ℕ) :=
  stamp (stamp h (back pre .nil) 1 (front post .nil)) (front post .nil) 0 (back pre .nil)

theorem splice_runs (s : Mem) {pre post : List ℕ} {a : ℕ}
    (union : s.heap=h ∪ frame) (ok : At h values e (pre++a::post))
    (head : s.reg 0=front (pre++a::post) .nil) (victim : s.reg 6=.ptr a) :
    ∃t,(splice.code 7).Runs s t 15 s.size ∧ t.heap=excise h pre post ∪ frame ∧
      t.reg 0=front (pre++post) .nil ∧ t.reg 3=s.reg 3 ∧
      Changed h (excise h pre post) (pre++a::post) ∧
      At (excise h pre post) values (unlinked e pre post) (pre++post) := by
  let l := back pre .nil
  let r := front post .nil
  let t := ((s.put 7 .nil).put 1 l).put 2 r
  have live : a∈pre++a::post := List.mem_append_right pre List.mem_cons_self
  have left : Inside (pre++a::post) l :=
    (last_inside pre).mono (fun _ h => List.mem_append_left _ h)
  have right : Inside (pre++a::post) r :=
    (first_inside post).mono (fun _ h => List.mem_append_right _ (.tail _ h))
  obtain ⟨row,rd,_,_,n,p⟩ := ok.rows _ live
  have both := ((thread_append ..).mp ok.chain).2
  have prev : row 3=l := p.trans both.1
  have next : row 2=r := n.trans both.2.1
  have lk : s.heap.lookup a=some row := by
    rw [union,Finmap.lookup_union_left (ok.rows.allocated live),rd]
  have load : (ops [.assignment (.clear 7),.read 6 3 1,.read 6 2 2] : Text).exec s=
      some ⟨t.reg,h ∪ frame⟩ := by
    simp [ops,Script.exec,Atom.exec,Assignment.eval,Store.put,victim,lk,prev,next,t]
    exact union
  have nil : t.reg 7=.nil := rfl
  have a₁ : t.reg 1=l := rfl
  have a₂ : t.reg 2=r := rfl
  have one := patch_exec (frame:=frame) t.reg ok.rows 1 1 2 nil (a₁.symm ▸ left)
  rw [a₁,a₂] at one
  have mid := ok.rows.stamp l 1 r
  have two := patch_exec (frame:=frame) t.reg mid 2 0 1 nil (a₂.symm ▸ right)
  rw [a₂,a₁] at two
  let out : Mem := ⟨Function.update t.reg 0 (front (pre++post) .nil),excise h pre post ∪ frame⟩
  have exec : splice.exec s=some out := by
    unfold splice
    rw [Script.exec,load,Option.bind_some,Script.exec,one,Option.bind_some,
      Script.exec,two,Option.bind_some]
    have on : t.reg 0=front (pre++a::post) .nil := head
    cases pre with
    | nil =>
      simp [Script.exec,Comparison.target,assign,Atom.exec,Assignment.eval,out,Store.put,
        a₁,a₂,nil,l,r,excise]
    | cons i is =>
      change t.reg 0=.ptr i at on
      simp [Script.exec,Comparison.target,a₁,nil,out,excise,l,r,back,List.getLast?_cons,
        show Function.update t.reg 0 (.ptr i)=t.reg by rw [←on,Function.update_eq_self]]
  refine ⟨out,(splice.sound 7 exec).1,rfl,rfl,rfl,
    (stamp_changed ok.rows left 1 r).trans (stamp_changed mid right 0 l),
    ⟨?_,unlink_thread ok.chain ok.nodup,?_⟩⟩
  · intro i hi
    exact (mid.stamp r 0 l) i (List.mem_append.mpr ((List.mem_append.mp hi).imp_right
      (fun v => .tail _ v)))
  · exact ok.nodup.sublist ((List.Sublist.cons a (List.Sublist.refl post)).append_left pre)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Roster
