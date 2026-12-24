module
public import DCH.Unified.Merger.PhysMergerFinal.Retire.Program
import Mathlib.Tactic

/-! Repair the previous cell's forward link after the selected worklist cell
has been reclaimed. Only the last header in the retained prefix can change. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Retire
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SplitterFast (fastSplitter)


def walk : ℕ → Step R_tp 10
  | 0 => .write (port 0) 9 (high 0)
  | n+1 => .seq (.read (port 0) 9 (port 0)) (walk n)

def relink : ℕ → Step R_tp 10
  | 0 => .copy (high 0) (high 16)
  | n+1 => .seq (.copy (high 16) (port 0)) (walk n)

def Relink (h g : Heap) (pre : List SiteData) (next : Word) : Prop :=
  (pre = [] ∧ g = h) ∨ ∃ xs v row, pre = xs ++ [v] ∧ h.lookup v.addr = some row ∧
    g = h.insert v.addr (Function.update row 9 next)

variable {s t : State} {h g : Heap} {pre post : List SiteData} {x y z : SiteData} {next : Word}

theorem Relink.domain (r : Relink h g pre next) : g.keys = h.keys := by
  rcases r with ⟨_,rfl⟩|⟨_,_,_,_,read,rfl⟩
  · rfl
  have mem := Finmap.mem_of_lookup_eq_some read
  ext i
  rw [Finmap.mem_keys,Finmap.mem_insert,Finmap.mem_keys]
  exact ⟨fun p => p.elim (fun e => e.symm ▸ mem) id,.inr⟩

theorem Relink.away (r : Relink h g pre next) {i : ℕ}
    (off : ∀ v ∈ pre, i ≠ v.addr) : g.lookup i = h.lookup i := by
  rcases r with ⟨_,rfl⟩|⟨xs,v,_,rfl,_,rfl⟩
  · rfl
  exact Finmap.lookup_insert_of_ne _ (off v (by simp))

private theorem Relink.prepend (r : Relink h g (y :: pre) next) (x : SiteData) :
    Relink h g (x :: y :: pre) next := by
  rcases r with ⟨eq,_⟩|⟨xs,v,row,eq,rd,heap⟩
  · contradiction
  exact .inr ⟨x::xs,v,row,congrArg (List.cons x) eq,rd,heap⟩

private theorem walk_runs (cur : s.reg (port 0) = .ptr x.addr)
    (next : bankRegs s 0 = front (post.map SiteData.addr))
    (work : Worklist h (x :: pre ++ z::post))
    (nd : ((x :: pre ++ z::post).flatMap SiteData.ids).Nodup)
    (gone : Deletes h s.heap z.ids) (rest : Worklist s.heap post) :
    ∃ t, (walk pre.length).exec s = some t ∧ saved t = saved s ∧
      Relink s.heap t.heap (x :: pre) (front (post.map SiteData.addr)) ∧
      Worklist t.heap (x :: pre ++ post) := by
  induction pre generalizing s x with
  | nil =>
    obtain ⟨⟨p,q,l,r,a,b,hd,lo,hi⟩,_⟩ := work
    rw [List.cons_append,List.flatMap_cons,List.nodup_append] at nd
    have away {i : ℕ} (mi : i ∈ x.ids) {row : Row} (rd : h.lookup i = some row) :=
      (gone.away _ (fun hit => nd.2.2 _ mi _
        (List.mem_flatMap.mpr ⟨z,by simp,hit⟩) rfl)).trans rd
    have site := away (by simp [SiteData.ids]) hd
    have one := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp
      (List.nodup_append.mp nd.1).1).1).1).1
    have sep := (List.nodup_cons.mp one).1
    let row := siteRow x p q l r (front (post.map SiteData.addr))
    let t := {s with heap := s.heap.insert x.addr row}
    have arg : s.reg (high 0) = front (post.map SiteData.addr) := next
    have same (w : Word) : Function.update (siteRow x p q l r w) 9 (s.reg (high 0)) = row := by
      rw [arg]
      funext j
      fin_cases j <;> rfl
    refine ⟨t,?_,rfl,?_,?_⟩
    · rw [List.length_nil,walk,Step.exec_write _ _ _ cur site,same]
    · right
      exact ⟨[],x,_,rfl,site,by rw [←arg,same]⟩
    refine ⟨⟨p,q,l,r,a,b,Finmap.lookup_insert _,?_,?_⟩,Phase.worklist_move rest ?_⟩
    · exact (Finmap.lookup_insert_of_ne _ (fun e => sep (by simp [e]))).trans
        (away (by simp [SiteData.ids]) lo)
    · exact (Finmap.lookup_insert_of_ne _ (fun e => sep (by simp [e]))).trans
        (away (by simp [SiteData.ids]) hi)
    intro i hit row rd
    have ne : i ≠ x.addr := fun eq => nd.2.2 x.addr (by simp [SiteData.ids]) i
      (List.mem_append_right z.ids hit) eq.symm
    exact (Finmap.lookup_insert_of_ne _ ne).trans rd
  | cons y pre ih =>
    obtain ⟨⟨p,q,l,r,a,b,hd,lo,hi⟩,tail⟩ := work
    rw [List.cons_append,List.flatMap_cons,List.nodup_append] at nd
    have away {i : ℕ} (mi : i ∈ x.ids) : i ∉ z.ids := fun hit => nd.2.2 _ mi _
      (List.mem_flatMap.mpr ⟨z,by simp,hit⟩) rfl
    have site := (gone.away _ (away (by simp [SiteData.ids]))).trans hd
    let u := s.put (port 0) (.ptr y.addr)
    have go : (Step.read (port 0) 9 (port 0)).exec s = some u := Step.exec_read _ _ _ cur site
    have bank : saved u = saved s := by funext j;simp [u,Fusion.reg_saved,Store.put,apart]
    obtain ⟨t,run,keep,link,ok⟩ := ih (s:=u) (x:=y) (by simp [u,Store.put])
      ((congrFun bank _).trans next) tail nd.2.1 gone rest
    have carry {i : ℕ} (mi : i ∈ x.ids) {row : Row} (rd : h.lookup i = some row) :
        t.heap.lookup i = some row := by
      refine (link.away ?_).trans ((gone.away _ (away mi)).trans rd)
      intro v m
      exact nd.2.2 _ mi _ (List.mem_flatMap.mpr
        ⟨v,List.mem_append_left _ m,by simp [SiteData.ids]⟩)
    exact ⟨t,Step.exec_seq go run,keep.trans bank,link.prepend x,
      ⟨p,q,l,r,a,b,carry (by simp [SiteData.ids]) hd,carry (by simp [SiteData.ids]) lo,
        carry (by simp [SiteData.ids]) hi⟩,ok⟩

private theorem walk_bill (n : ℕ) : (walk n).cost = 2*n+1 ∧ (walk n).allocs = 0 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => simp [walk,Step.cost,Step.allocs,ih.1,ih.2];omega

private theorem relink_bill (n : ℕ) : (relink n).cost = 2*n+1 ∧ (relink n).allocs = 0 := by
  cases n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n => simp [relink,Step.cost,Step.allocs,(walk_bill n).1,(walk_bill n).2];omega

theorem relink_runs (head : bankRegs s 16 = front ((pre ++ z::post).map SiteData.addr))
    (next : bankRegs s 0 = front (post.map SiteData.addr))
    (work : Worklist h (pre ++ z::post))
    (nd : ((pre ++ z::post).flatMap SiteData.ids).Nodup)
    (gone : Deletes h s.heap z.ids) (rest : Worklist s.heap post) :
    ∃ t, ((relink pre.length).toRoutine (port 27)).Runs s t (2*pre.length+1) s.size ∧
      Relink s.heap t.heap pre (front (post.map SiteData.addr)) ∧ Worklist t.heap (pre ++ post) ∧
      bankRegs t 16 = front ((pre ++ post).map SiteData.addr) ∧
      ∀ j ≠ laneReg 16, saved t j = saved s j := by
  have call {u} (run : (relink pre.length).exec s = some u) :
      ((relink pre.length).toRoutine (port 27)).Runs s u (2*pre.length+1) s.size := by
    refine (Step.sound _ _ run).1.mono (relink_bill _).1.le ?_
    simp [(relink_bill _).2]
  cases pre with
  | nil =>
    let t := s.put (high 16) (s.reg (high 0))
    refine ⟨t,call rfl,.inl ⟨rfl,rfl⟩,rest,?_,?_⟩
    · change t.reg (high 16) = _
      simp [t,Store.put]
      exact next
    intro j ne
    have diff : slot j ≠ slot (laneReg 16) := Fusion.slots_ne (mt Fin.ext ne)
    simp [t,Store.put,high,Fusion.reg_saved,diff]
  | cons x pre =>
    let u := s.put (port 0) (s.reg (high 16))
    have bank : saved u = saved s := by
      funext j
      simp [u,Store.put,Fusion.reg_saved,apart]
    have cur : u.reg (port 0) = .ptr x.addr := by simp [u,Store.put];exact head
    obtain ⟨t,run,keep,link,post⟩ := walk_runs (s:=u) cur ((congrFun bank _).trans next)
      work nd gone rest
    have eq := keep.trans bank
    exact ⟨t,call (Step.exec_seq rfl run),link,post,(congrFun eq _).trans head,
      fun j _ => congrFun eq j⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Retire
