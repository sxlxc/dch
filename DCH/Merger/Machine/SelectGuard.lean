module

public import DCH.Merger.Machine.InwardGuard
public import DCH.Merger.Machine.GuardPair
public import DCH.Merger.Machine.BranchCode
public import DCH.Merger.Machine.SharedHandle
import Mathlib.Tactic

/-! A fixed guard program directly observes both roof heights at the true
neighbor. On the outer side it runs the bounded directional row walk. On
the inner side it loads the old equality from that source edge's incidence
record. Both paths return through the same exit. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.GuardSelect
open PointerMachine FingerTree.Code FingerTree.Code.Flow Historical Set Overlay GuardIndex GuardSeek
open scoped Classical
variable {S V : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "End" => SiteEnd S V G
local notation "R" => GuardSeek.Row S V G
local notation "Prior" => discretize V G

def prefixCode (b : Fin 5) : Block (Fin 5) := match b.val with
  | 0 => ⟨[.read 0 0 2,.read 0 1 3],.less 3 2 1 2⟩
  | 1 => ⟨[.read 0 3 0,.read 0 3 0],.go 4⟩
  | 2 => ⟨[.read 0 2 0],.go 3⟩
  | _ => ⟨[],.stop⟩

abbrev dispatch (d : Bool) (pc : Label prefixCode) := if pc=entry prefixCode 3 then entry (blocks d) 0 else entry (blocks d) 4
abbrev code (d : Bool) := Branch.switchCode (instruction prefixCode) (instruction (blocks d)) (dispatch d)
abbrev start (d : Bool) := Link.left (Fintype.card (Pos (blocks d))) (entry prefixCode 0)
abbrev finish (d : Bool) := Link.right (Fintype.card (Pos prefixCode)) (entry (blocks d) 4)

structure Descriptor (h : Storage) (d : Bool) (loc : End→ℕ) (xs : List R) (Q : Finset (PointCertificate S V G))
    (X : Finset (EdgeEquality S V G)) (x : ℝ) (addr : ℕ) : Prop where
  inner : FingerTree.Code.read h addr 0=some (.scalar (roof (UpperChain S) x))
  outer : FingerTree.Code.read h addr 1=some (.scalar (roof (UpperChain Prior) x))
  rows : FingerTree.Code.read h addr 2=some (GuardSeek.head xs)
  inward : ∀ e : EdgeEquality S V G, Nearest (!d) Q X (.equality e) x → key d x<key d e.point.1 →
    ∃ link, FingerTree.Code.read h addr 3=some (.ptr link) ∧ FingerTree.Code.read h link 3=some (.ptr (loc (.equality e)))

theorem run {a b : End} (archive : Sites table a b) (d : Bool) (loc : End→ℕ) (xs : List R) (m : Memory)
    {addr : ℕ} {x center : ℝ} (arg : m.regs 0=.ptr addr)
    (desc : Descriptor m.heap d loc xs archive.certs archive.equalities x addr)
    (src : Thread m.heap d loc xs) (indexed : Indexed d archive.certs archive.equalities xs x)
    (ord : key d x<key d center) (dom : x∈Icc a.point.1 b.point.1) (inner : InnerSpan (UpperChain Prior) center)
    (above : roof (UpperChain S) center<roof (UpperChain Prior) center)
    (elig : ∃ p∈a::archive.records, key d (face d p).1≤key d x)
    (apart : (archive.certs : Set (PointCertificate S V G)).PairwiseDisjoint PointCertificate.interval)
    (spaced : SpliceView.SpacedOn V G (fields archive.certs archive.equalities) (forwardZone S V G))
    (wing : x∈forwardZone S V G → ∀ p, Nearest d archive.certs archive.equalities p x → ∀ z, key d z∈Ioo (key d p.point.1) (key d x) → z∈forwardZone S V G)
    (bound : ∃ z∈fields archive.certs archive.equalities, key d x≤key d z.1) :
    ∃ (n : Memory) (p : End), Trace (withCode (code d)) ⟨start d,m.regs,m.heap⟩ ⟨finish d,n.regs,n.heap⟩ 105 m.heap.keys.card ∧
      GuardSeek.Preserves m n ∧ n.regs 0=.ptr (loc p) ∧ Choice d archive.certs archive.equalities x center p := by
  let y := roof (UpperChain S) x
  let v := roof (UpperChain Prior) x
  let u := (m.set 2 (.scalar y)).set 3 (.scalar v)
  have first := SharedHandle.doRead (dst:=2) m arg desc.inner
  have arg' : (m.set 2 (.scalar y)).regs 0=.ptr addr := by simpa [Memory.set,Function.update] using arg
  have second := SharedHandle.doRead (dst:=3) (m.set 2 (.scalar y)) arg' desc.outer
  have go := block prefixCode (b:=0) (dst:=if v<y then 1 else 2) (m:=m) (n:=u)
    (by simp [prefixCode,runOps,first,second,u,y,v])
    (by simp [prefixCode,Jump.target,u,Memory.set,Function.update])
  have cur : u.regs 0=.ptr addr := by simpa [u,Memory.set,Function.update] using arg
  by_cases neg : v<y
  · have no : x∉forwardZone S V G := neg.not_ge
    obtain ⟨p,chosen⟩ := archive.choose d x center ord dom inner above elig
    cases chosen with
    | outside near sign => exact (no sign).elim
    | inside e mem arc near =>
      obtain ⟨link,attached,value⟩ := desc.inward e near arc.1
      let n := (u.set 0 (.ptr link)).set 0 (.ptr (loc (.equality e)))
      have rd := SharedHandle.doRead (dst:=0) u cur attached
      have next_ := SharedHandle.doRead (dst:=0) (u.set 0 (.ptr link)) (show (u.set 0 (.ptr link)).regs 0=.ptr link by simp [Memory.set]) value
      have chosen := block prefixCode (b:=1) (dst:=4) (m:=u) (n:=n)
        (by simp [prefixCode,runOps,rd,next_,n]) rfl
      rw [ite_eq_left neg] at go
      have out := Branch.head (instruction (blocks d)) (dispatch d) (go.then_ chosen) (halt prefixCode (b:=4) rfl rfl n)
      have distinct : entry prefixCode (4 : Fin 5)≠entry prefixCode 3 := by
        intro eq; exact (by decide : (4 : Fin 5)≠3) (congrArg Sigma.fst ((Fintype.equivFin (Pos prefixCode)).injective eq))
      have path : Trace (withCode (code d)) ⟨start d,m.regs,m.heap⟩ ⟨finish d,n.regs,n.heap⟩ 7 m.heap.keys.card := by
        simpa [dispatch,distinct,prefixCode,Link.liftState,Flow.state,Op.allocations,n,u,Memory.set] using out
      refine ⟨n,.equality e,path.weaken (by decide) le_rfl,⟨rfl,?_⟩,by simp [n,Memory.set],.inside e mem arc near no⟩
      intro i hi
      have a : i≠0 := by omega
      have b : i≠2 := by omega
      have c : i≠3 := by omega
      simp [n,u,Memory.set,Function.update,a,b,c]
  · have side : x∈forwardZone S V G := le_of_not_gt neg
    let j := u.set 0 (GuardSeek.head xs)
    have field := SharedHandle.doRead (dst:=0) u cur desc.rows
    have chosen := block prefixCode (b:=2) (dst:=3) (m:=u) (n:=j) (by simp [prefixCode,runOps,field,j]) rfl
    rw [ite_eq_right neg] at go
    have out := Branch.head (instruction (blocks d)) (dispatch d) (go.then_ chosen) (halt prefixCode (b:=3) rfl rfl j)
    have prefix_ : Trace (withCode (code d)) ⟨start d,m.regs,m.heap⟩
        (Link.liftState (code d) (Link.right (Fintype.card (Pos prefixCode))) (At d 0 j)) 6 m.heap.keys.card := by
      simpa [dispatch,prefixCode,Link.liftState,Flow.state,At,Op.allocations,j,u,Memory.set] using out
    obtain ⟨e,em,le⟩ := elig
    obtain ⟨n,p,_,walk,pr,ptr,_,_,_,near⟩ := guard_on d loc xs j src (by simp [j,Memory.set]) indexed ⟨e,(archive.index e).mpr em,le⟩ apart spaced (wing side) bound
    have body := Link.lift_trace (code d) (Link.right (Fintype.card (Pos prefixCode))) (fun pc _ => Branch.switch_right ..) walk
    refine ⟨n,p,by simpa [j,u,Memory.set,Link.liftState,Flow.state,At] using prefix_.then_ body,⟨pr.1,?_⟩,ptr,.outside near side⟩
    intro i hi
    have a : i≠0 := by omega
    have b : i≠2 := by omega
    have c : i≠3 := by omega
    rw [pr.2 i hi]; simp [j,u,Memory.set,Function.update,a,b,c]

end DCH.Merger.Physical.GuardSelect
