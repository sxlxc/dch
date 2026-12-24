module

public import DCH.Merger.Machine.LostEqualityClosePorts

/-! Run the native writer on every emitted band, preserving the
marked archive's fields outside the owner records. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open scoped Classical

/-- A phase callback transfers the four references directly from
its record. No search of the site directory takes place here. -/
def GuardArgs.load (a : GuardArgs) (s : Mem) :=
  (((s.put 70 a.left).put 71 a.right).put 72 (.ptr a.guard)).put 73 a.tag

def safePort (j : Reg) := j∉[70,71,72,73,80]

theorem GuardArgs.keep (a : GuardArgs) (s : Mem) (j : Reg) (safe : safePort j) :
    (a.load s).reg j=s.reg j := by
  simp only [safePort,List.mem_cons,List.not_mem_nil,or_false,not_or] at safe
  simp only [GuardArgs.load,Store.put,Function.update_of_ne safe.1,Function.update_of_ne safe.2.1,
    Function.update_of_ne safe.2.2.1,Function.update_of_ne safe.2.2.2.1]

/-- One list-end test, one link read, four argument loads, one call
and the native guard writer. All calls use the same private fields.
The loop is tail recursive and allocates no heap records. -/
inductive Feed : List GuardArgs → Mem → Mem → ℕ → Prop
  | done (s : Mem) : Feed [] s s 1
  | step {s t u : Mem} {a : GuardArgs} {args : List GuardArgs} {n}
      (write : (pushGuard.code 5).Runs (a.load s) t 9 s.size)
      (rest : Feed args t u n) : Feed (a::args) s u (16+n)

def FeedFrame (s t : Mem) (ids : List ℕ) :=
  t.heap.keys=s.heap.keys ∧
  (∀j f,j∉ids ∨ f∉[6,1,2,4] → read t.heap j f=read s.heap j f) ∧
  ∀j : Reg,safePort j → t.reg j=s.reg j

variable {owner : SiteKey→ℕ} {pub : Point→EndRow}
local notation "ids" => fun d : Draft => owner (Draft.key d)
local notation "encode" => Draft.args owner pub

theorem feed (s : Mem) (ds stack : List Draft) (older : Pending s.heap owner pub stack)
    (top : s.reg 80=guardHead owner stack) (fresh : ((ds++stack).map ids).Nodup)
    (live : ∀d∈ds,owner d.key∈s.heap.keys) :
    ∃t,Feed (ds.map encode) s t (16*ds.length+1) ∧
      Pending t.heap owner pub (ds.reverse++stack) ∧
      t.reg 80=guardHead owner (ds.reverse++stack) ∧ FeedFrame s t (ds.map ids) := by
  induction ds generalizing s stack with
  | nil =>
    exact ⟨s,.done s,older,top,rfl,fun _ _ _ => rfl,fun _ _ => rfl⟩
  | cons d ds ih =>
    have clean := List.nodup_cons.mp fresh
    let a := (encode d).load s
    have stop : a.reg 80=guardHead owner stack := by
      change s.reg 80=_
      exact top
    have off (z) (m : z∈stack) : owner z.key≠owner d.key := by
      intro eq
      exact clean.1 (List.mem_map.mpr ⟨z,List.mem_append_right _ m,eq⟩)
    obtain ⟨u,push,current,head_,keys,frame,regs⟩ :=
      push_guard a d older (live _ List.mem_cons_self) off (by rfl) (by rfl) (by rfl) (by rfl) stop
    have held : ((ds++d::stack).map ids).Nodup := by
      apply (List.perm_middle.map ids).nodup_iff.mpr
      exact fresh
    have next (z) (mz : z∈ds) : owner z.key∈u.heap.keys := keys.symm ▸ live _ (.tail _ mz)
    obtain ⟨t,run,last,top_,size,fields,same⟩ := ih u (d::stack) current head_ held next
    rw [List.map_cons,List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      Nat.mul_succ,Nat.add_comm (16*ds.length),Nat.add_assoc]
    refine ⟨t,.step push run,last,top_,size.trans keys,?_,?_⟩
    · intro j f m
      rw [List.map_cons,List.mem_cons,not_or] at m
      exact (fields _ _ (m.imp_left And.right)).trans (frame _ _ (m.imp_left And.left))
    · intro j safe
      have ne : j≠80 := fun h => safe (h ▸ (by decide : (80 : Reg)∈[70,71,72,73,80]))
      exact (same j safe).trans ((regs j ne).trans ((encode d).keep s j safe))

end DCH.Merger.Physical.PaperReplace.EqualityIndex
