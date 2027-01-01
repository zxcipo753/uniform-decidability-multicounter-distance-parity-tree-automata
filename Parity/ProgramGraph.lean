module
public import Parity.TransferComplete

@[expose] public section
namespace Parity
set_option maxHeartbeats 1500000
variable {Q : Type} {k : ℕ} [DecidableEq Q]

abbrev ProgramToken (Q : Type) (k : ℕ) := (Q × (Fin k → Bool) × (Fin k → Fin 3)) ⊕ Fin k

def mayClear (P : Program Q k) : Option Q → Bool
  | none => true
  | some q => P.event q

def controlGraph (P : Program Q k) : TransferGraph (Option Q) (ProgramToken Q k)
    (Fin (regDivisor k)) :=
  { entry := some P.start
    terminal := mayClear P
    enabled := fun q a => match a with
      | .inl (r,z,u) =>
        match q with
        | none => false
        | some p => decide (P.next p z = some (r,u))
      | .inr _ => mayClear P q
    target := fun _ a => match a with
      | .inl (r,_,_) => some r
      | .inr _ => none
    machine := fun q a => match a with
      | .inl (_,z,u) => encodeMove (mayClear P q) z u
      | .inr i => divideDigit i }

theorem clear_arcs (P : Program Q k) (q : Option Q) (start : mayClear P q = true)
    (l : UWord k) (ok : clearing l) : ArcWord (controlGraph P) q l := by
  induction l generalizing q with
  | nil => exact .done start
  | cons a l ih =>
    obtain ⟨i,rfl⟩ := ok _ (List.mem_cons_self ..)
    exact ArcWord.cons (G := controlGraph P) (p := q) (a := Sum.inr i) start (ih none rfl (fun b hb => ok b (List.mem_cons_of_mem _ hb)))

theorem path_arcs (P : Program Q k) (q : Q) (l : UWord k) (path : CodePath P q l) :
    ArcWord (controlGraph P) (some q) l := by
  induction path with
  | @stop q l h cl => exact clear_arcs P (some q) h l cl
  | @move p r z u l h _ ih =>
    exact ArcWord.cons (G := controlGraph P) (p := some p) (a := Sum.inl (r,z,u)) (decide_eq_true h) ih

theorem arcs_path (P : Program Q k) (q : Option Q) (l : UWord k)
    (h : ArcWord (controlGraph P) q l) :
    match q with
    | none => clearing l
    | some r => CodePath P r l := by
  induction h with
  | @done p last =>
    cases p with
    | none => exact fun _ m => by cases m
    | some p => exact .stop last (fun _ m => by cases m)
  | @cons p a l en tail ih =>
    cases a with
    | inl a =>
      obtain ⟨r,z,u⟩ := a
      cases p with
      | none => exact (Bool.false_ne_true en).elim
      | some p =>
        have chosen : P.next p z = some (r,u) := of_decide_eq_true en
        exact CodePath.move chosen ih
    | inr i =>
      have cl : clearing l := ih
      have whole : clearing (divideDigit i :: l) := by
        intro b m
        rcases List.mem_cons.mp m with rfl|h
        · exact ⟨i,rfl⟩
        exact cl _ h
      cases p with
      | none => exact whole
      | some p => exact CodePath.stop en whole

def requestTree (P : Program Q k) :=
  onSpine (transferMachine (controlGraph P) (divisor_positive k)
    (fun x => decide (unrelated k x)))

theorem request_language (P : Program Q k) (t : Tree Bool) (n : ℕ) :
    mixedLevel (requestTree P) t n ↔
      ∃ x, header (t ∘ down) x ∧ LengthLevel (programWords P) x n := by
  rw [requestTree,transfer_language]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  have gate : unrelated k (x % regDivisor k) ↔ unrelated k x := by
    apply forall_congr'
    intro i
    exact not_congr (Nat.dvd_mod_iff (dvd_trans
      (Finset.dvd_prod_of_mem digitP (Finset.mem_univ i)) (dvd_mul_left _ _)))
  simp only [decide_eq_true_eq,gate]
  constructor
  · rintro ⟨pos,cop,l,path,paid⟩
    exact ⟨l,⟨pos,cop,arcs_path P (some P.start) l path⟩,paid⟩
  rintro ⟨l,⟨pos,cop,path⟩,paid⟩
  exact ⟨pos,cop,l,path_arcs P _ _ path,paid⟩

end Parity
