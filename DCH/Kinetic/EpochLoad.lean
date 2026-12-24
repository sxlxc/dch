module

public import DCH.Kinetic.EpochHandles

/-! Reinstall surviving lines in a fresh kinetic epoch at the same time.
The public line address stays fixed when reinsertion allocates a new local
address. The relocation table records the address actually returned by
each invocation of the public insertion operation. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic

open Cslib.Algorithms.Lean

structure Loaded (K H : Type) {D} (A : Instance H D) (j : ℕ) (t : ℝ) where
  state : EpochState K H A j t
  location : Address → Option Address

def loadLines {K H D j t} {A : Instance H D} (P : Primary K)
    (s : EpochState K H A j t) : List (Address × Point) → TimeM ℕ (Option (Loaded K H A j t))
  | [] => ⟨some ⟨s,fun _ => none⟩,1⟩
  | (i,a)::xs =>
    let step := s.insert P a
    match step.ret with
    | none => ⟨none,step.time+1⟩
    | some (v,localId) =>
      let rest := loadLines P v xs
      ⟨rest.ret.map (fun res => {res with location := Function.update res.location i (some localId)}),
        step.time+rest.time+2⟩

def Loaded.read {K H D j t} {A : Instance H D} (z : Loaded K H A j t) (i : Address) :=
  (z.location i).bind z.state.directory.lineAt

theorem loadLines_ok {K H D j t} {A : Instance H D} (P : Primary K)
    (xs : List (Address × Point)) (s : EpochState K H A j t) {n} (ok : s.OK P n)
    (addresses : (xs.map Prod.fst).Nodup) (lines : (xs.map Prod.snd).Nodup)
    (fresh : ∀ p ∈ xs.map Prod.snd, p ∉ s.layer.live P)
    (large : 256 ≤ j) (cap : n + xs.length ≤ 2^(j+1)) :
    let out := loadLines P s xs
    ∃ z, out.ret = some z ∧ z.state.OK P (n+xs.length) ∧
      z.state.layer.live P = s.layer.live P ∪ (xs.map Prod.snd).toFinset ∧
      z.state.directory.fresh = s.directory.fresh + xs.length ∧
      (∀ k < s.directory.fresh, z.state.directory.lineAt k = s.directory.lineAt k) ∧
      (∀ i a, (i,a) ∈ xs → z.read i = some a) ∧
      (∀ i, i ∉ xs.map Prod.fst → z.location i = none) ∧
      out.time + z.state.credit P ≤ s.credit P + xs.length*(3000*(A.factor+P.factor+1)*j+2)+1 := by
  induction xs generalizing n s with
  | nil => exact ⟨_,rfl,by simpa using ok,by simp,rfl,fun _ _ => rfl,by simp,by simp,by simp [loadLines]; omega⟩
  | cons head xs ih =>
    obtain ⟨i,a⟩ := head
    simp only [List.map_cons,List.nodup_cons] at addresses lines
    obtain ⟨v,k,step,vok,vlive,_,work⟩ := s.insert_ok P ok a (fresh a (by simp)) large (by simp at cap; omega)
    obtain ⟨id,vfresh,atV⟩ := EpochState.handles_insert P step
    have now (p) (hp : p ∈ xs.map Prod.snd) : p ∉ v.layer.live P := by
      rw [vlive,Finset.mem_insert,not_or]
      exact ⟨fun e => lines.1 (e ▸ hp),fresh p (by simp [hp])⟩
    obtain ⟨z,rest,zok,zlive,zfresh,old,placed,missing,tailCost⟩ :=
      ih v vok addresses.2 lines.2 now (by simp at cap; omega)
    let res := {z with location := Function.update z.location i (some k)}
    refine ⟨res,by simp [loadLines,step,rest,res],by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using zok,
      ?_,?_,?_,?_,?_,?_⟩
    · change z.state.layer.live P = _
      rw [zlive,vlive]; ext p; simp
    · change z.state.directory.fresh = _
      simp [zfresh,vfresh,id,Nat.add_comm,Nat.add_left_comm]
    · intro m hm
      change z.state.directory.lineAt m = _
      rw [old m (by rw [vfresh,id]; exact Nat.lt_succ_of_lt hm),atV m,ite_eq_right (id ▸ hm.ne)]
    · intro m p mem
      rcases List.mem_cons.mp mem with he | ht
      · cases he
        simp only [Loaded.read,res,Function.update_self,Option.bind_some]
        rw [old k (by rw [vfresh]; exact Nat.lt_succ_self _),atV k,ite_eq_left rfl]
      · have ne : m ≠ i := fun eq => addresses.1 (eq ▸ List.mem_map_of_mem (f := Prod.fst) ht)
        simpa [Loaded.read,res,ne] using placed m p ht
    · intro m hn
      simp only [List.map_cons,List.mem_cons,not_or] at hn
      simp [res,hn.1,missing _ hn.2]
    · change (loadLines P s ((i,a)::xs)).time+z.state.credit P ≤ _
      rw [loadLines,step]
      rw [List.length_cons,Nat.succ_mul xs.length]
      change (s.insert P a).time + (loadLines P v xs).time + 2 + z.state.credit P ≤ _
      omega

end DCH.Kinetic
