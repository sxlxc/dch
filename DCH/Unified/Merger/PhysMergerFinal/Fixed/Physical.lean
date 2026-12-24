module
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Wire
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Source
import Mathlib.Tactic

/-! Embed the patch scan in the two-phase machine. The first twenty high registers remain available to the enclosing worklist routine. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value : Word}

namespace Fixed
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
variable {v r q : State} {y x : SiteData} {g g' : Heap} {a : Enclosed w t}
  {pre post ys zs : List SiteData} {j : ℕ}

def top (i : Fin 32) : Fin 32 :=
  if i.val = 16 then 0 else if i.val = 17 then 12 else
    if i.val = 18 then 13 else if i.val = 19 then 15 else i

def wire (i : Fin 32) : Fin R_tp :=
  if h : i.val < 16 then port ⟨i.val+1,by omega⟩ else ColumnRay.high (top i)

def slots : Fin 32 ↪ Fin R_tp where
  toFun := wire
  inj' := by
    intro i j eq
    unfold wire at eq
    split at eq <;> split at eq
    · exact Fin.ext (Nat.add_right_cancel (congrArg (@Fin.val R_tp) eq))
    · exact (Fusion.separate _ _ eq).elim
    · exact (Fusion.separate _ _ eq.symm).elim
    have ne : (top i).val = (top j).val := Nat.add_left_cancel (congrArg (@Fin.val R_tp) eq)
    unfold top at ne
    split_ifs at ne <;> omega

def refresh (east : Bool) : Machine := RegisterMap.program (Meter.check east) slots

structure Saved (v r : State) : Prop where
  upper : ∀ i : Fin 32, i.val < 20 → bankRegs r i = bankRegs v i
  lower : ∀ i : Fin 32, i.val = 0 ∨ 16 < i.val → (low r).reg i = (low v).reg i

theorem Saved.trans (first : Saved v r) (last : Saved r q) : Saved v q :=
  ⟨fun i h => (last.upper i h).trans (first.upper i h),
    fun i h => (last.lower i h).trans (first.lower i h)⟩

theorem Saved.padded (k : Saved v r) {vs : List Loc} {phi : ℕ} {o : Heap}
    (pad : Padded v vs phi o) : Padded r vs phi o := by
  rw [Padded,k.lower 0 (by decide),k.lower 24 (by decide),k.lower 25 (by decide),
    k.upper 16 (by decide),k.upper 17 (by decide),k.upper 18 (by decide),k.upper 19 (by decide)]
  exact pad

theorem saved_store {u : Splitter.Mem} (k : Meter.Keep (RegisterMap.gather slots v) u) :
    Saved v (RegisterMap.store slots v.reg u) := by
  constructor
  · intro i hi
    by_cases m : ∃ j, slots j = ColumnRay.high i
    · obtain ⟨j,eq⟩ := m
      have range : 16 ≤ j.val ∧ j.val ≤ 19 := by
        change wire j = _ at eq
        unfold wire at eq
        split at eq
        · exact (Fusion.separate _ _ eq).elim
        have e : (top j).val = i.val := Nat.add_left_cancel (congrArg (@Fin.val R_tp) eq)
        unfold top at e
        split_ifs at e <;> omega
      change (RegisterMap.store slots v.reg u).reg (ColumnRay.high i) = v.reg (ColumnRay.high i)
      rw [←eq]
      exact (RegisterMap.inside ..).trans (k _ range.1 range.2)
    exact RegisterMap.outside slots v.reg u.reg (not_exists.mp m)
  intro i hi
  apply RegisterMap.outside
  intro j
  change wire j ≠ _
  unfold wire
  split
  · apply Fusion.ports;intro bad;have h : j.val+1 = i.val := congrArg Fin.val bad;omega
  exact (Fusion.separate _ _).symm

def Valid (w : Work root I J K G u b flip p xs h f s out) (y : SiteData) (east : Bool) :=
  (boundary y east).kind = .equality ∨ ∃ z ∈ stream false w.hist,
    boundary y east = boundary z east ∧ Refresh.Clear w z east

theorem Valid.line (valid : Valid w y east) (inc : Contains w.ext g)
    (notEq : (boundary y east).kind ≠ .equality) :
    ∃ l, (boundary y east).kind = .established ∧ (boundary y east).line = some l ∧
      TaggedPointRow g l.a.cache l.a.point ∧ TaggedPointRow g l.b.cache l.b.point := by
  obtain ⟨z,mem,same,_,_,flag⟩ := valid.resolve_left notEq
  rw [same] at notEq ⊢
  obtain ⟨τ,⟨input,_⟩,⟨i,match_,_⟩,_⟩ := (w.ordered.and flag).exists
  change (boundary z east).matches τ east i at match_
  cases i with
  | equality => exact (notEq match_.1).elim
  | selected c =>
    obtain ⟨kind,_,line,m,adj,_⟩ := match_
    have hit : line ∈ z.lo.line ∨ line ∈ z.hi.line := by
      cases east
      · exact .inl m
      exact .inr m
    obtain ⟨ma,mb⟩ := w.line_sources mem hit
    let S := ((painted τ J G).side (!b)).toFinset
    have bound (d : Loc) (old : d ∈ w.x.all) (hd : d.eval τ ∈ upperVertices S) :
        d ∈ w.data.lane (!b) := by
      rw [w.post.model.other]
      have other : d ∉ w.x.lane b := by
        intro bad
        have present := List.mem_map_of_mem (f:=Loc.eval τ) bad
        rw [show (w.x.lane b).map (Loc.eval τ) = _ from (input.cert.directions b).source] at present
        exact Finset.disjoint_left.mp input.fr.oldDis (upperVertices_subset _ hd)
          (List.mem_toFinset.mpr present)
      cases b <;> simp only [Data.all,List.mem_append,Bool.not_false,Bool.not_true] at old ⊢ <;> tauto
    have cache := (front_pinned w.post inc (!b)).caches
    exact ⟨line,kind,m,cache _ (bound _ ma adj.1),cache _ (bound _ mb adj.2.1)⟩

def Change (g g' : Heap) (y : SiteData) (east : Bool) (x : SiteData) :=
  (x = y ∧ g' = g) ∨ ∃ l c d,
    (boundary y east).kind = .established ∧ (boundary y east).line = some l ∧
    x = revised y east l c d ∧
    g' = g.insert l.addr (lineRow (DisjointCoreTwoPhase.Scan.record l c (some d) none))

structure Regs (w : Work root I J K G u b flip p xs h f s out) (v : State) : Prop where
  west : bankRegs v 12 = .ptr w.lo.cache
  stop : bankRegs v 13 = .ptr w.hi.cache
  zero : bankRegs v 15 = .nil

theorem Regs.keep (args : Regs w v) (k : Saved v r) : Regs w r :=
  ⟨(k.upper _ (by decide)).trans args.west,(k.upper _ (by decide)).trans args.stop,
    (k.upper _ (by decide)).trans args.zero⟩

/-- Every old vertex of the physical patch is one of the three
decoded neighbors. The newly allocated packet carries exact tags. -/
theorem patch_markers (inc : Contains w.ext g) :
    ∀ v ∈ w.lo :: (w.vs ++ [w.hi]), ¬scalarTag g v.addr := by
  obtain ⟨_,_,post⟩ := w.post.slab
  obtain ⟨pre,tail,old,now⟩ := w.post.model.span
  have side {d : Bool} (v : Loc) (m : v ∈ w.data.lane d) : v.side = d := by
    obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp m
    exact ((w.post.lanes d).cells _ lt).1
  intro v hit
  have mv : v ∈ w.data.lane b := by simp at hit; simp [now]; tauto
  obtain ⟨_,_,idx⟩ := w.post.live b v mv
  obtain ⟨_,rd,_,mark⟩ := idx.loc
  rintro ⟨row,lookup,bad⟩
  cases Option.some.inj (lookup.symm.trans (inc _ _ rd))
  rcases mark with ok | ⟨_,prior,_,tag⟩
  · rw [ok] at bad
    cases key : v.shortcut <;> rw [key] at bad <;> contradiction
  have same : v ∈ w.x.lane b := by
    have other : v ∉ w.x.lane (!b) := by
      rw [←w.post.model.other]
      intro m
      have eq := (side v mv).symm.trans (side v m)
      cases b <;> contradiction
    cases b <;> simp only [Data.all,List.mem_append,Bool.not_false,Bool.not_true] at prior other ⊢ <;> tauto
  have nd := (w.post.lanes b).unique.of_map
  have lane : w.data.lane b = (pre ++ (w.lo :: (w.vs ++ [w.hi]))) ++ tail := by simp [now]
  rw [lane] at nd
  obtain ⟨first,_,last⟩ := List.nodup_append.mp nd
  have no : v ∉ pre := fun m => (List.nodup_append.mp first).2.2 _ m _ hit rfl
  have off : v ∉ tail := fun m => last _ (List.mem_append_right _ hit) _ m rfl
  apply post.decoded v _ tag
  simp [old,no,off] at same
  simpa using same

theorem refresh_runs (args : Regs w v) (head : bankRegs v 0 = .ptr y.addr)
    (inc : Contains w.ext v.heap) (site : Meter.Site v.heap y east) (valid : Valid w y east) :
    ∃ r x, (refresh east).Runs v r (Meter.time east xs.length) v.size ∧
      Saved v r ∧ Checked w y east x ∧ Change v.heap r.heap y east x := by
  obtain ⟨⟨_,_,path⟩,links⟩ := w.slice inc
  obtain ⟨q,go,k,done⟩ := Meter.check_runs (s:=RegisterMap.gather slots v) site head
    args.west args.stop args.zero (valid.line inc) (front_pinned w.post inc b) path
    (w.post.lanes b).unique (patch_markers inc) links
  have run := RegisterMap.runs _ slots v.reg go
  rw [RegisterMap.store_gather,w.patch_length] at run
  have kept := saved_store (v:=v) k
  rcases done with ⟨kind,hp⟩|⟨kind,l,m,⟨hp,no⟩|⟨c,d,pair,yes,hp⟩⟩
  · exact ⟨_,y,run,kept,.inl ⟨kind,rfl⟩,.inl ⟨rfl,hp⟩⟩
  · exact ⟨_,y,run,kept,.inr ⟨kind,l,m,.inl ⟨rfl,no⟩⟩,.inl ⟨rfl,hp⟩⟩
  exact ⟨_,_,run,kept,.inr ⟨kind,l,m,.inr ⟨c,d,pair,yes,rfl⟩⟩,
    .inr ⟨l,c,d,kind,m,rfl,hp⟩⟩

end Fixed
end DCH.Unified.Merger.PhysMergerFinal.Start
